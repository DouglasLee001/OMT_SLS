#pragma once
#include "nia_omt_proof_handoff.h"
#include <iomanip>
#include <sstream>

namespace nia {
inline std::string serialize_omt_proof_feedback(const std::map<std::string,uint64_t>& values) {
    std::ostringstream out;
    out<<values.size()<<'\n';
    for(const auto& item:values)out<<std::quoted(item.first)<<' '<<item.second<<'\n';
    return out.str();
}
inline bool parse_omt_proof_feedback(const std::string& text,std::map<std::string,uint64_t>& result) {
    if(text.size()>1024*1024)return false;
    std::istringstream in(text);size_t count;
    if(!(in>>count)||count>8192)return false;
    std::map<std::string,uint64_t> parsed;
    for(size_t i=0;i<count;++i){
        std::string name,value;
        if(!(in>>std::quoted(name)>>value)||name.empty()||name.size()>4096||value.empty()||
            value.size()>20||value.find_first_not_of("0123456789")!=std::string::npos)return false;
        uint64_t weight;
        try{weight=std::stoull(value);}catch(const std::exception&){return false;}
        if(!parsed.emplace(name,weight).second)return false;
    }
    in>>std::ws;if(!in.eof())return false;result=std::move(parsed);return true;
}
struct OmtProofTrace {
    unsigned version = 1;
    std::string source, objective, direction, incumbent;
    OmtProofHandoffHints hints;
};
namespace proof_trace_detail {
inline bool name(const std::string&s){return !s.empty()&&s.size()<=4096;}
inline bool integer(const std::string&s,bool nonnegative=false){if(s.empty()||s.size()>4096)return false;size_t at=0;if(s[0]=='-'){if(nonnegative||s.size()==1)return false;at=1;}for(;at<s.size();++at)if(s[at]<'0'||s[at]>'9')return false;return true;}
inline std::string magnitude(const std::string&s){size_t at=!s.empty()&&s[0]=='-'?1:0;while(at<s.size()&&s[at]=='0')++at;return at==s.size()?"0":s.substr(at);}
inline int magnitude_compare(const std::string&a,const std::string&b){if(a.size()!=b.size())return a.size()<b.size()?-1:1;return a==b?0:a<b?-1:1;}
inline int integer_compare(const std::string&a,const std::string&b){auto av=magnitude(a),bv=magnitude(b);const bool an=a[0]=='-'&&av!="0",bn=b[0]=='-'&&bv!="0";if(an!=bn)return an?-1:1;return magnitude_compare(av,bv)*(an?-1:1);}
inline std::string absolute_difference(const std::string&a,const std::string&b){auto av=magnitude(a),bv=magnitude(b);const bool add=(a[0]=='-'&&av!="0")!=(b[0]=='-'&&bv!="0");if(!add&&magnitude_compare(av,bv)<0)av.swap(bv);std::string result;int carry=0;size_t i=av.size(),j=bv.size();while(i||j){int x=i?av[--i]-'0':0,y=j?bv[--j]-'0':0,n=add?x+y+carry:x-y-carry;if(add){carry=n/10;n%=10;}else{carry=n<0;if(carry)n+=10;}result.push_back(char('0'+n));}if(add&&carry)result.push_back(char('0'+carry));while(result.size()>1&&result.back()=='0')result.pop_back();std::reverse(result.begin(),result.end());return result.empty()?"0":result;}
inline bool point(const std::map<std::string,std::string>&p,bool ints=false){if(p.size()>8192)return false;for(const auto&v:p)if(!name(v.first)||v.second.size()>4096||(ints&&!integer(v.second)))return false;return true;}
inline bool booleans(const std::map<std::string,bool>&p,const std::map<std::string,std::string>&ints){if(p.size()>8192)return false;for(const auto&v:p)if(!name(v.first)||ints.count(v.first))return false;return true;}
inline bool source_empty(const OmtProofSourceObservation&s){return s.values.empty()&&s.boolean_values.empty()&&s.provenance.empty()&&!s.source_objective_available&&s.source_objective.empty()&&!s.native_objective_available&&s.native_objective.empty()&&!s.source_formula_checked&&!s.source_formula_satisfied&&!s.native_formula_checked&&!s.native_formula_satisfied&&!s.objective_agreement_checked&&!s.objective_agrees;}
inline bool source_default(const OmtProofSourceObservation&s){return s.status=="unavailable"&&s.role=="unverified_values"&&s.reason=="projection_not_requested"&&source_empty(s);}
inline bool source_observation(const OmtProofSourceObservation&s){
    if((s.status!="available"&&s.status!="unavailable"&&s.status!="resource_exhausted")||
       (s.role!="unverified_values"&&s.role!="verified_source_point"&&s.role!="derived_counterfactual")||s.reason.size()>4096)return false;
    if(s.status!="available")return !s.reason.empty()&&s.role!="verified_source_point"&&source_empty(s);
    if(!point(s.values,true)||!booleans(s.boolean_values,s.values)||s.provenance.size()!=s.values.size()+s.boolean_values.size())return false;
    for(const auto&p:s.provenance){const auto&v=p.second;if((!s.values.count(p.first)&&!s.boolean_values.count(p.first))||!name(p.first)||!name(v.method)||v.native_name.size()>4096||(v.native_binding_preserved&&v.native_name.empty()))return false;}
    if((s.source_objective_available?!integer(s.source_objective):!s.source_objective.empty())||
       (s.native_objective_available?!integer(s.native_objective):!s.native_objective.empty())||
       (s.source_formula_satisfied&&!s.source_formula_checked)||(s.native_formula_satisfied&&!s.native_formula_checked)||
       (s.objective_agrees&&!s.objective_agreement_checked))return false;
    if(s.objective_agreement_checked&&(!s.source_objective_available||!s.native_objective_available||
       s.objective_agrees!=(integer_compare(s.source_objective,s.native_objective)==0)))return false;
    if(s.role=="verified_source_point"&&(!s.source_formula_checked||!s.source_formula_satisfied||!s.native_formula_checked||!s.native_formula_satisfied||!s.objective_agreement_checked||!s.objective_agrees))return false;
    return true;
}
inline bool source_types(const OmtProofHandoffHints&h){
    std::set<std::string>ints,bools;auto add=[&](const OmtProofSourceObservation&s){for(const auto&v:s.values){if(bools.count(v.first)||s.boolean_values.count(v.first))return false;ints.insert(v.first);}for(const auto&v:s.boolean_values){if(ints.count(v.first))return false;bools.insert(v.first);}return true;};
    if(!add(h.incumbent_source_observation))return false;for(const auto&f:h.blocked_moves)if(!add(f.source_observation))return false;for(const auto&f:h.repair_states)if(!add(f.source_observation))return false;return true;
}
inline bool legacy(const OmtProofFrame&f){return !f.metadata_present&&f.boolean_values.empty()&&f.kind.empty()&&!f.sequence&&!f.episode&&f.native_objective.empty()&&f.incumbent_at_capture.empty();}
inline bool native_types(const OmtProofHandoffHints&h){std::set<std::string>ints,bools;auto add=[&](const std::map<std::string,std::string>&i,const std::map<std::string,bool>&b){for(const auto&v:i){if(bools.count(v.first)||b.count(v.first))return false;ints.insert(v.first);}for(const auto&v:b){if(ints.count(v.first))return false;bools.insert(v.first);}return true;};if(!add(h.variable_values,h.variable_boolean_values))return false;for(const auto&f:h.blocked_moves)if(!add(f.values,f.boolean_values))return false;for(const auto&f:h.repair_states)if(!add(f.values,f.boolean_values))return false;return true;}
inline bool frame(const OmtProofFrame&f,const std::string&kind,const std::string&direction){
    if(!f.metadata_present||f.kind!=kind||!f.sequence||!point(f.values,true)||!booleans(f.boolean_values,f.values)||!integer(f.objective_gain,true)||!integer(f.native_objective)||!integer(f.incumbent_at_capture)||f.changed_variables.size()>8192)return false;
    if((kind=="boundary"&&f.episode)||(kind=="strict_repair"&&!f.episode))return false;
    std::set<std::string>changed;for(const auto&v:f.changed_variables)if(!name(v)||!changed.insert(v).second||(!f.values.count(v)&&!f.boolean_values.count(v)))return false;
    if(kind=="strict_repair"){const int relation=integer_compare(f.native_objective,f.incumbent_at_capture);if((direction=="min"?relation>=0:relation<=0)||magnitude(f.objective_gain)!=absolute_difference(f.native_objective,f.incumbent_at_capture))return false;}
    return true;
}
inline bool uint64(std::istream&in,uint64_t&value){std::string text;if(!(in>>text)||text.empty()||text.size()>20||text.find_first_not_of("0123456789")!=std::string::npos)return false;try{value=std::stoull(text);}catch(const std::exception&){return false;}return true;}
inline bool count(std::istream&in,size_t&value,size_t limit){uint64_t v;if(!uint64(in,v)||v>limit)return false;value=size_t(v);return true;}
inline bool text(std::istream&in,std::string&value,bool require_quoted){in>>std::ws;if(require_quoted&&in.peek()!='"')return false;return bool(in>>std::quoted(value));}
inline bool bit(std::istream&in,bool&value){std::string token;if(!(in>>token)||(token!="0"&&token!="1"))return false;value=token=="1";return true;}
}
// V1/V2 retain their exact native wire layouts. V3 appends separately typed
// source observations; older versions refuse to silently erase that payload.
inline std::string serialize_omt_proof_trace(const OmtProofTrace&trace){
    namespace td=proof_trace_detail;const bool v3=trace.version==3,v2=trace.version>=2;
    if(trace.version!=1&&trace.version!=2&&!v3)return {};
    if(trace.hints.support_points.size()>64||trace.hints.blocked_moves.size()>64||trace.hints.repair_states.size()>64)return {};
    if(!v3){if(!td::source_default(trace.hints.incumbent_source_observation))return {};for(const auto&f:trace.hints.blocked_moves)if(!td::source_default(f.source_observation))return {};for(const auto&f:trace.hints.repair_states)if(!td::source_default(f.source_observation))return {};}
    if(!v2){if(!trace.hints.variable_boolean_values.empty()||!trace.hints.repair_states.empty())return {};for(const auto&f:trace.hints.blocked_moves)if(!td::legacy(f))return {};}
    else{
        if((trace.direction!="min"&&trace.direction!="max")||!td::integer(trace.incumbent)||!td::point(trace.hints.variable_values,true)||!td::booleans(trace.hints.variable_boolean_values,trace.hints.variable_values))return {};
        if(trace.hints.variable_pressure.size()>8192||!td::point(trace.hints.relaxation_values))return {};
        for(const auto&v:trace.hints.variable_pressure)if(!td::name(v.first))return {};
        for(const auto&p:trace.hints.support_points)if(!td::point(p))return {};
        std::set<uint64_t>sequences;for(const auto&f:trace.hints.blocked_moves)if(!td::frame(f,"boundary",trace.direction)||!sequences.insert(f.sequence).second)return {};
        for(const auto&f:trace.hints.repair_states)if(!td::frame(f,"strict_repair",trace.direction)||!sequences.insert(f.sequence).second)return {};
        if(!td::native_types(trace.hints))return {};
    }
    if(v3){
        const auto&best=trace.hints.incumbent_source_observation;
        if(!td::source_observation(best)||(best.native_objective_available&&td::integer_compare(best.native_objective,trace.incumbent)!=0)||!td::source_types(trace.hints))return {};
        for(const auto*bank:{&trace.hints.blocked_moves,&trace.hints.repair_states})for(const auto&f:*bank){const auto&s=f.source_observation;if(!td::source_observation(s)||(s.native_objective_available&&td::integer_compare(s.native_objective,f.native_objective)!=0))return {};}
    }
    std::ostringstream out;out<<"OMT_PROOF_TRACE "<<trace.version<<'\n'<<std::quoted(trace.source)<<' '<<std::quoted(trace.objective)<<' '<<std::quoted(trace.direction)<<' '<<std::quoted(trace.incumbent)<<'\n';
    auto point=[&](const std::map<std::string,std::string>&values){out<<values.size()<<'\n';for(const auto&v:values)out<<std::quoted(v.first)<<' '<<std::quoted(v.second)<<'\n';};
    auto boolean_point=[&](const std::map<std::string,bool>&values){out<<values.size()<<'\n';for(const auto&v:values)out<<std::quoted(v.first)<<' '<<(v.second?1:0)<<'\n';};
    auto frame=[&](const OmtProofFrame&f){point(f.values);out<<std::quoted(f.objective_gain)<<' '<<f.changed_variables.size()<<'\n';for(const auto&v:f.changed_variables)out<<std::quoted(v)<<'\n';if(v2){out<<std::quoted(f.kind)<<' '<<f.sequence<<' '<<f.episode<<' '<<std::quoted(f.native_objective)<<' '<<std::quoted(f.incumbent_at_capture)<<'\n';boolean_point(f.boolean_values);}};
    point(trace.hints.variable_values);if(v2)boolean_point(trace.hints.variable_boolean_values);
    out<<trace.hints.variable_pressure.size()<<'\n';for(const auto&v:trace.hints.variable_pressure)out<<std::quoted(v.first)<<' '<<v.second<<'\n';
    out<<trace.hints.support_points.size()<<'\n';for(const auto&p:trace.hints.support_points)point(p);
    out<<trace.hints.blocked_moves.size()<<'\n';for(const auto&f:trace.hints.blocked_moves)frame(f);
    if(v2){out<<trace.hints.repair_states.size()<<'\n';for(const auto&f:trace.hints.repair_states)frame(f);}point(trace.hints.relaxation_values);
    if(v3){
        auto source=[&](const OmtProofSourceObservation&s){
            out<<std::quoted(s.status)<<' '<<std::quoted(s.role)<<' '<<std::quoted(s.reason)<<'\n';point(s.values);boolean_point(s.boolean_values);
            out<<s.provenance.size()<<'\n';for(const auto&p:s.provenance)out<<std::quoted(p.first)<<' '<<std::quoted(p.second.method)<<' '<<std::quoted(p.second.native_name)<<' '<<p.second.native_binding_preserved<<'\n';
            out<<s.source_objective_available<<' '<<std::quoted(s.source_objective)<<' '<<s.native_objective_available<<' '<<std::quoted(s.native_objective)<<'\n'
               <<s.source_formula_checked<<' '<<s.source_formula_satisfied<<' '<<s.native_formula_checked<<' '<<s.native_formula_satisfied<<' '<<s.objective_agreement_checked<<' '<<s.objective_agrees<<'\n';
        };
        out<<"OMT_SOURCE_OBSERVATIONS 1\n";source(trace.hints.incumbent_source_observation);
        for(const auto*bank:{&trace.hints.blocked_moves,&trace.hints.repair_states}){out<<bank->size()<<'\n';for(const auto&f:*bank){out<<f.sequence<<'\n';source(f.source_observation);}}
    }
    auto result=out.str();return result.size()>16*1024*1024?std::string():result;
}
inline bool parse_omt_proof_trace(const std::string&text,OmtProofTrace&result){
    namespace td=proof_trace_detail;if(text.empty()||text.size()>16*1024*1024)return false;std::istringstream in(text);OmtProofTrace candidate;std::string magic;uint64_t version;
    if(!(in>>magic)||magic!="OMT_PROOF_TRACE"||!td::uint64(in,version)||(version!=1&&version!=2&&version!=3))return false;candidate.version=unsigned(version);const bool v3=version==3,v2=version>=2;
    if(!td::text(in,candidate.source,v2)||!td::text(in,candidate.objective,v2)||!td::text(in,candidate.direction,v2)||!td::text(in,candidate.incumbent,v2)||(candidate.direction!="min"&&candidate.direction!="max")||(v2&&!td::integer(candidate.incumbent)))return false;
    auto point=[&](std::map<std::string,std::string>&values,bool ints=false){size_t count;if(!td::count(in,count,8192))return false;for(size_t i=0;i<count;++i){std::string name,value;if(!td::text(in,name,v2)||!td::text(in,value,v2)||!td::name(name)||value.size()>4096||(ints&&!td::integer(value))||!values.emplace(name,value).second)return false;}return true;};
    auto boolean_point=[&](std::map<std::string,bool>&values,const std::map<std::string,std::string>&ints){size_t count;if(!td::count(in,count,8192))return false;for(size_t i=0;i<count;++i){std::string name,value;if(!td::text(in,name,true)||!(in>>value)||!td::name(name)||(value!="0"&&value!="1")||ints.count(name)||!values.emplace(name,value=="1").second)return false;}return true;};
    std::set<uint64_t>sequences;
    auto frame=[&](OmtProofFrame&f,const std::string&kind){size_t count;if(!point(f.values,v2)||!td::text(in,f.objective_gain,v2)||!td::count(in,count,8192)||f.objective_gain.size()>4096)return false;f.changed_variables.resize(count);std::set<std::string>changed;for(auto&name:f.changed_variables)if(!td::text(in,name,v2)||!td::name(name)||!changed.insert(name).second)return false;
        if(v2){f.metadata_present=true;if(!td::text(in,f.kind,true)||!td::uint64(in,f.sequence)||!td::uint64(in,f.episode)||!td::text(in,f.native_objective,true)||!td::text(in,f.incumbent_at_capture,true)||!boolean_point(f.boolean_values,f.values)||!td::frame(f,kind,candidate.direction)||!sequences.insert(f.sequence).second)return false;}return true;};
    if(!point(candidate.hints.variable_values,v2)||(v2&&!boolean_point(candidate.hints.variable_boolean_values,candidate.hints.variable_values)))return false;
    size_t count;if(!td::count(in,count,8192))return false;for(size_t i=0;i<count;++i){std::string name;uint64_t weight;if(!td::text(in,name,v2)||!td::name(name)||!td::uint64(in,weight)||!candidate.hints.variable_pressure.emplace(name,weight).second)return false;}
    if(!td::count(in,count,64))return false;candidate.hints.support_points.resize(count);for(auto&p:candidate.hints.support_points)if(!point(p))return false;
    if(!td::count(in,count,64))return false;candidate.hints.blocked_moves.resize(count);for(auto&f:candidate.hints.blocked_moves)if(!frame(f,"boundary"))return false;
    if(v2){if(!td::count(in,count,64))return false;candidate.hints.repair_states.resize(count);for(auto&f:candidate.hints.repair_states)if(!frame(f,"strict_repair"))return false;}
    if(!point(candidate.hints.relaxation_values)||(v2&&!td::native_types(candidate.hints)))return false;
    if(v3){
        uint64_t source_version;if(!(in>>magic)||magic!="OMT_SOURCE_OBSERVATIONS"||!td::uint64(in,source_version)||source_version!=1)return false;
        auto source=[&](OmtProofSourceObservation&s){
            if(!td::text(in,s.status,true)||!td::text(in,s.role,true)||!td::text(in,s.reason,true)||!point(s.values,true)||!boolean_point(s.boolean_values,s.values))return false;
            size_t count;if(!td::count(in,count,16384))return false;for(size_t i=0;i<count;++i){std::string name;OmtProofSourceValueProvenance p;if(!td::text(in,name,true)||!td::text(in,p.method,true)||!td::text(in,p.native_name,true)||!td::bit(in,p.native_binding_preserved)||!s.provenance.emplace(name,std::move(p)).second)return false;}
            if(!td::bit(in,s.source_objective_available)||!td::text(in,s.source_objective,true)||!td::bit(in,s.native_objective_available)||!td::text(in,s.native_objective,true)||
               !td::bit(in,s.source_formula_checked)||!td::bit(in,s.source_formula_satisfied)||!td::bit(in,s.native_formula_checked)||!td::bit(in,s.native_formula_satisfied)||!td::bit(in,s.objective_agreement_checked)||!td::bit(in,s.objective_agrees))return false;
            return td::source_observation(s);
        };
        if(!source(candidate.hints.incumbent_source_observation))return false;
        const auto&best=candidate.hints.incumbent_source_observation;if(best.native_objective_available&&td::integer_compare(best.native_objective,candidate.incumbent)!=0)return false;
        for(auto*bank:{&candidate.hints.blocked_moves,&candidate.hints.repair_states}){size_t count;if(!td::count(in,count,64)||count!=bank->size())return false;for(auto&f:*bank){uint64_t sequence;if(!td::uint64(in,sequence)||sequence!=f.sequence||!source(f.source_observation))return false;const auto&s=f.source_observation;if(s.native_objective_available&&td::integer_compare(s.native_objective,f.native_objective)!=0)return false;}}
        if(!td::source_types(candidate.hints))return false;
    }
    in>>std::ws;if(!in.eof())return false;result=std::move(candidate);return true;
}
} // namespace nia
