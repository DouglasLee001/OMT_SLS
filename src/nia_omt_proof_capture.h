#pragma once
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <cmath>
#include <string>
#include <utility>
#include <vector>

namespace nia {
// Value-only observation of the existing native search. This object neither
// selects moves nor consumes the search RNG. Formatting is deferred to handoff.
class OmtProofCapture {
public:
    using Assignment=std::vector<__int128_t>;
    using Move=std::vector<std::pair<size_t,__int128_t>>;
    struct Frame {
        Assignment values;
        std::vector<size_t> changed;
        mpz_class native_objective,incumbent,objective_gain;
        uint64_t sequence=0,episode=0;
        bool repair=false;
    };
private:
    struct Bank {std::vector<Frame> frames;double next=0;};
    Bank boundary_,repair_;
    uint64_t sequence_=0,episode_=0,copies_=0,boundary_samples_=0,repair_samples_=0;
    bool episode_active_=false;
    mpz_class episode_bound_;
    bool minimize_;
    static constexpr size_t capacity_=16;
    static constexpr double spacing_=.25;
    bool better(const mpz_class&a,const mpz_class&b)const{return minimize_?a<b:a>b;}
    Frame capture_move(const Assignment& before,const Move& move){
        Frame frame;
        frame.values=before;
        ++copies_;
        for(const auto& [variable,value]:move)if(variable<before.size()){
            if(frame.values[variable]!=value)frame.changed.push_back(variable);
            frame.values[variable]=value;
        }
        std::sort(frame.changed.begin(),frame.changed.end());
        frame.changed.erase(std::unique(frame.changed.begin(),frame.changed.end()),frame.changed.end());
        return frame;
    }
    void insert(Bank&bank,Frame value){
        value.sequence=++sequence_;
        for(auto&old:bank.frames)if(old.values==value.values){
            // Refresh this observation's actual episode/bound/age while keeping
            // a single representative of an identical native assignment.
            old=std::move(value);return;
        }
        if(bank.frames.size()<capacity_)bank.frames.push_back(std::move(value));
        else {
            auto oldest=std::min_element(bank.frames.begin(),bank.frames.end(),
                                        [](const Frame&a,const Frame&b){return a.sequence<b.sequence;});
            *oldest=std::move(value);
        }
    }
public:
    explicit OmtProofCapture(bool minimize):minimize_(minimize){}
    void reset_episode(){episode_active_=false;}
    bool boundary(double now,const Assignment&before,const Move&move,
                  const mpz_class&objective,const mpz_class&before_objective,
                  const mpz_class&incumbent){
        if(!std::isfinite(now)||now<0||now<boundary_.next||!better(objective,before_objective))return false;
        boundary_.next=now+spacing_;
        Frame f=capture_move(before,move);
        if(f.changed.empty())return false;
        f.native_objective=objective;f.incumbent=incumbent;
        f.objective_gain=objective-before_objective;if(f.objective_gain<0)f.objective_gain=-f.objective_gain;
        insert(boundary_,std::move(f));++boundary_samples_;return true;
    }
    // The caller is committing this evaluated move. Materialize its post-move
    // assignment and changed coordinates only when the repair bank will sample.
    bool repair(double now,const Assignment&before,const Move&move,
                 bool infeasible,bool has_incumbent,const mpz_class&objective,
                 const mpz_class&incumbent){
        if(!std::isfinite(now)||now<0||!has_incumbent||!infeasible||!better(objective,incumbent)){
            episode_active_=false;return false;
        }
        if(!episode_active_||episode_bound_!=incumbent){
            episode_active_=true;episode_bound_=incumbent;++episode_;
        }
        if(now<repair_.next)return false;
        repair_.next=now+spacing_;
        Frame f=capture_move(before,move);
        f.native_objective=objective;
        f.incumbent=incumbent;f.episode=episode_;f.repair=true;
        // A repair frame records improvement depth relative to the incumbent,
        // not the objective difference of its last repair step.
        f.objective_gain=objective-incumbent;if(f.objective_gain<0)f.objective_gain=-f.objective_gain;
        insert(repair_,std::move(f));++repair_samples_;return true;
    }
    const std::vector<Frame>&boundary_frames()const{return boundary_.frames;}
    const std::vector<Frame>&repair_frames()const{return repair_.frames;}
    uint64_t episodes()const{return episode_;}
    uint64_t assignment_copies()const{return copies_;}
    uint64_t boundary_samples()const{return boundary_samples_;}
    uint64_t repair_samples()const{return repair_samples_;}
};
} // namespace nia
