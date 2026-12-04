#pragma once
#include <algorithm>
#include <cstddef>
#include <functional>
#include <string>
#include <utility>
#include <vector>

namespace nia {
using OmtCertificateColumnId = std::size_t;
enum class OmtCertificateColumnMasterStatus { feasible, infeasible, unknown, resource };
enum class OmtCertificateColumnPricingStatus { complete, unknown, resource };
enum class OmtCertificateColumnGenerationStatus { found, full_pool_obstruction, unknown, resource };
enum class OmtCertificateColumnGenerationSource { input, seed, checkpoint, master, pricing };

template<class Weight> struct OmtCertificateColumnMasterResult {
    OmtCertificateColumnMasterStatus status = OmtCertificateColumnMasterStatus::unknown;
    // Exactly one weight per active column, in the supplied active order.
    // 'feasible' attests that the caller already checked the exact current goal.
    std::vector<Weight> weights;
    std::string reason;
};
struct OmtCertificateColumnPricingResult {
    OmtCertificateColumnPricingStatus status = OmtCertificateColumnPricingStatus::unknown;
    // 'complete' attests exact separation of the failed active cone, exact goal
    // checks and pricing of the ENTIRE fixed catalog. Every eligible ID must
    // occur exactly once and must be absent from active. Empty is meaningful
    // only with this complete status; timeout/unknown is never an obstruction.
    std::vector<OmtCertificateColumnId> eligible;
    std::string reason;
};
struct OmtCertificateColumnSeed {
    // Set only after caller checks a goal-valid functional and full-catalog
    // prices. A necessary support set is NOT an active-cone separator.
    bool verified = false;
    std::vector<OmtCertificateColumnId> eligible;
    std::string provenance;
};
struct OmtCertificateColumnGenerationOptions {
    std::size_t catalog_size;
    OmtCertificateColumnId mandatory_column;
    // Exact permutation of [0,catalog_size), shared by initialization and
    // subsequent column addition. No hidden source-order truncation.
    std::vector<OmtCertificateColumnId> ranking;
    std::size_t initial_columns = 12; // Includes mandatory; clipped only to N.
    std::vector<OmtCertificateColumnSeed> seeds;
    OmtCertificateColumnGenerationOptions(std::size_t count,
        OmtCertificateColumnId mandatory, std::vector<OmtCertificateColumnId> order)
        : catalog_size(count), mandatory_column(mandatory), ranking(std::move(order)) {}
};
template<class Weight> struct OmtCertificateColumnGenerationCallbacks {
    std::function<OmtCertificateColumnMasterResult<Weight>(
        const std::vector<OmtCertificateColumnId>&)> master;
    std::function<OmtCertificateColumnPricingResult(
        const std::vector<OmtCertificateColumnId>&)> separate_and_price;
    // Required. Return false when the caller's charged allowance expires.
    // Callbacks own all algebra/checking costs and report resource explicitly.
    // Unexpected exceptions propagate; this loop does not reinterpret them.
    std::function<bool()> checkpoint;
};
template<class Weight> struct OmtCertificateColumnGenerationResult {
    OmtCertificateColumnGenerationStatus status = OmtCertificateColumnGenerationStatus::unknown;
    OmtCertificateColumnGenerationSource source = OmtCertificateColumnGenerationSource::input;
    std::string reason;
    // Only found publishes weights. Active is ascending and unique on every
    // outcome; weights use exactly that same supplied master order. Ranking
    // determines selection priority, independently of this canonical order.
    std::vector<OmtCertificateColumnId> active;
    std::vector<Weight> weights;
    std::size_t initial_columns = 0, added_columns = 0;
    std::size_t master_calls = 0, pricing_calls = 0;
};

// Generic monotone restricted-master loop. It knows only column IDs and does
// not evaluate/round weights, implement separation, check source certificates,
// optimize cardinality, or treat a rank bound as a runtime capacity limit.
// Seeds greedily cover initial columns only; every failed master still needs
// its OWN verified separator/full-price callback before adding another column.
template<class Weight>
OmtCertificateColumnGenerationResult<Weight> run_omt_certificate_column_generation(
    const OmtCertificateColumnGenerationOptions& options,
    const OmtCertificateColumnGenerationCallbacks<Weight>& callbacks) {
    using Status = OmtCertificateColumnGenerationStatus;
    using Source = OmtCertificateColumnGenerationSource;
    using Id = OmtCertificateColumnId;
    OmtCertificateColumnGenerationResult<Weight> result;
    auto finish = [&](Status status, Source source, const std::string& reason) {
        result.status=status;result.source=source;result.reason=reason;
        if(status!=Status::found)result.weights.clear();
        return std::move(result);
    };
    if(!callbacks.master || !callbacks.separate_and_price || !callbacks.checkpoint)
        return finish(Status::unknown,Source::input,"required callback missing");
    auto checkpoint = [&](const char* where) {
        if(callbacks.checkpoint())return true;
        result.status=Status::resource;result.source=Source::checkpoint;
        result.reason=where;result.weights.clear();return false;
    };
    if(!checkpoint("before input validation"))return result;
    const std::size_t n=options.catalog_size;
    if(!n || options.mandatory_column>=n || !options.initial_columns || options.ranking.size()!=n)
        return finish(Status::unknown,Source::input,"invalid catalog, mandatory ID, initial size or ranking size");
    std::vector<bool> seen(n,false),active(n,false);
    for(Id id:options.ranking){
        if(!checkpoint("validating ranking"))return result;
        if(id>=n || seen[id])return finish(Status::unknown,Source::input,"ranking is not an exact catalog permutation");
        seen[id]=true;
    }
    std::vector<std::vector<std::size_t>> seed_membership(n);
    std::vector<bool> covered;
    bool empty_seed=false;std::string empty_seed_reason;
    for(const auto& seed:options.seeds){
        if(!checkpoint("validating seed"))return result;
        std::vector<Id> ordered=seed.eligible;
        std::sort(ordered.begin(),ordered.end());
        for(std::size_t i=0;i<ordered.size();++i){
            if(!checkpoint("validating seed IDs"))return result;
            if(ordered[i]>=n || (i && ordered[i]==ordered[i-1]))
                return finish(Status::unknown,Source::seed,"seed IDs must be unique and in range");
        }
        if(!seed.verified)continue;
        if(ordered.empty()){
            if(!empty_seed)empty_seed_reason=seed.provenance.empty()?"verified full-pool seed has empty eligible set":seed.provenance;
            empty_seed=true;continue;
        }
        const auto index=covered.size();covered.push_back(false);
        for(Id id:ordered){
            if(!checkpoint("indexing verified seed"))return result;
            seed_membership[id].push_back(index);
        }
    }
    if(!checkpoint("after validating seeds"))return result;
    if(empty_seed)return finish(Status::full_pool_obstruction,Source::seed,empty_seed_reason);
    auto add = [&](Id id) {
        for(auto index:seed_membership[id]){
            if(!checkpoint("covering verified seed"))return false;
            covered[index]=true;
        }
        active[id]=true;
        result.active.insert(std::lower_bound(result.active.begin(),result.active.end(),id),id);
        return true;
    };
    if(!checkpoint("before mandatory column"))return result;
    if(!add(options.mandatory_column))return result;
    const auto initial=std::min(options.initial_columns,n);
    while(result.active.size()<initial){
        if(!checkpoint("initial greedy cover"))return result;
        Id best=n;std::size_t best_score=0;
        for(Id id:options.ranking){
            if(!checkpoint("scanning initial ranking"))return result;
            if(active[id])continue;
            std::size_t score=0;
            for(auto index:seed_membership[id]){
                if(!checkpoint("scoring initial seed cover"))return result;
                if(!covered[index])++score;
            }
            if(best==n || score>best_score){best=id;best_score=score;}
        }
        if(best==n)return finish(Status::unknown,Source::input,"initial ranking exhausted unexpectedly");
        if(!add(best))return result;
    }
    result.initial_columns=result.active.size();
    for(;;){
        if(!checkpoint("before master"))return result;
        ++result.master_calls;auto master=callbacks.master(result.active);
        if(!checkpoint("after master"))return result;
        if(master.status==OmtCertificateColumnMasterStatus::resource)
            return finish(Status::resource,Source::master,master.reason);
        if(master.status==OmtCertificateColumnMasterStatus::unknown)
            return finish(Status::unknown,Source::master,master.reason);
        if(master.status==OmtCertificateColumnMasterStatus::feasible){
            if(master.weights.size()!=result.active.size())
                return finish(Status::unknown,Source::master,"feasible master weight count differs from active count");
            result.weights=std::move(master.weights);
            return finish(Status::found,Source::master,master.reason);
        }
        if(master.status!=OmtCertificateColumnMasterStatus::infeasible)
            return finish(Status::unknown,Source::master,"invalid master status");
        if(!checkpoint("before exact separator and full pricing"))return result;
        ++result.pricing_calls;auto priced=callbacks.separate_and_price(result.active);
        if(!checkpoint("after exact separator and full pricing"))return result;
        if(priced.status==OmtCertificateColumnPricingStatus::resource)
            return finish(Status::resource,Source::pricing,priced.reason);
        if(priced.status==OmtCertificateColumnPricingStatus::unknown)
            return finish(Status::unknown,Source::pricing,priced.reason);
        if(priced.status!=OmtCertificateColumnPricingStatus::complete)
            return finish(Status::unknown,Source::pricing,"invalid pricing status");
        std::fill(seen.begin(),seen.end(),false);
        for(Id id:priced.eligible){
            if(!checkpoint("validating complete pricing"))return result;
            if(id>=n || seen[id] || active[id])
                return finish(Status::unknown,Source::pricing,"complete pricing contains duplicate, out-of-range or active ID");
            seen[id]=true;
        }
        if(!checkpoint("after validating complete pricing"))return result;
        if(priced.eligible.empty())return finish(Status::full_pool_obstruction,Source::pricing,
            priced.reason.empty()?"verified separator has no eligible column in full catalog":priced.reason);
        Id next=n;
        for(Id id:options.ranking){
            if(!checkpoint("ranking eligible new column"))return result;
            if(seen[id]){next=id;break;}
        }
        if(next==n)return finish(Status::unknown,Source::pricing,"nonempty eligible set has no ranked new column");
        if(!checkpoint("before adding priced column"))return result;
        if(!add(next))return result;
        ++result.added_columns;
    }
}
} // namespace nia
