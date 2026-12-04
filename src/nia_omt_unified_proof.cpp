#include "nia_omt_unified_proof.h"
#include "nia_omt_bound_propagation.h"
#include "nia_omt_bound_factor.h"
#include "nia_omt_bound_polynomial.h"
#include <chrono>
#include <cmath>
#include <iomanip>
#include <sstream>
#include <set>

namespace nia {
namespace {
using Clock=std::chrono::steady_clock;
struct Exhausted {};
constexpr size_t max_snapshot=16*1024*1024;
void write_region(std::ostream& out,const OmtBoundTreeRegion& value) {
    out<<value.depth<<' '<<value.intervals.size()<<'\n';
    for(const auto& i:value.intervals)
        out<<std::quoted(i.variable)<<' '<<std::quoted(i.lower)<<' '<<std::quoted(i.upper)<<'\n';
}
bool read_region(std::istream& in,OmtBoundTreeRegion& value) {
    size_t count;
    if(!(in>>value.depth>>count)||count>30000||value.depth>30000)return false;
    value.intervals.resize(count);
    for(auto& i:value.intervals)
        if(!(in>>std::quoted(i.variable)>>std::quoted(i.lower)>>std::quoted(i.upper)))return false;
    return true;
}
}
struct OmtUnifiedProof::Impl {
    z3::context& context;
    z3::expr_vector original, enriched;
    z3::expr objective;
    bool minimize, prepared=false;
    std::string identity;
    std::unique_ptr<OmtBoundTree> tree;
    std::unique_ptr<OmtBoundRelaxation> relaxation;
    std::unique_ptr<OmtBoundCertificate> certificate;
    OmtUnifiedProofOptions options;
    std::vector<std::string> certificate_records;
    std::string pending_certificate;
    // Hints only: a value can avoid an inapplicable lookup, but every positive
    // activation still checks the certificate and its actual numeric bound.
    std::vector<std::string> certificate_lower_hints;
    std::set<std::string> certificate_attempts;
    std::map<std::string,uint64_t> feedback;
    std::map<std::string,std::string> relaxation_point;
    OmtProofHandoffHints certificate_hints;
    uint64_t certificate_hint_fingerprint=0;
    bool certificate_source_retryable=false;
    bool source_gram_attempted=false;
    OmtUnifiedProofStats stats;
    Progress progress;
    Certificate certificate_output;
    Feedback feedback_output;
    Clock::time_point last_snapshot=Clock::now();
    std::vector<std::string> propagated;
    void publish_progress(bool force=false) {
        const auto now=Clock::now();
        if(progress&&(force||std::chrono::duration<double>(now-last_snapshot).count()>=.5)){
            auto value=snapshot();if(!value.empty()){progress(value);++stats.snapshots;}
            last_snapshot=Clock::now();
        }
    }

    Impl(z3::context& c,const z3::expr_vector& hard,const z3::expr& obj,bool min,const OmtUnifiedProofOptions& opt)
        :context(c),original(c),enriched(c),objective(obj),minimize(min),options(opt) {
        if(!options.reuse){options.certificate.cache_verified_quadratics=false;options.certificate.reuse=false;}
        if(&hard.ctx()!=&c||&obj.ctx()!=&c||!obj.is_int())
            throw std::invalid_argument("unified proof requires one context and an integer objective");
        std::ostringstream key;key<<min<<'\n'<<obj<<'\n';
        for(auto e:hard){original.push_back(e);key<<e<<'\n';}
        identity=key.str();
    }
    void finish_preparation(const Checkpoint& check,const z3::expr_vector* direct=nullptr) {
        if(check)check();
        enriched.resize(0);for(auto e:original)enriched.push_back(e);
        if(direct) {
            for(auto lemma:*direct){if(check)check();enriched.push_back(lemma);}
        }else{
        z3::func_decl_vector decls(context);z3::sort_vector sorts(context);
        std::vector<z3::expr> pending{objective};std::set<unsigned> seen,declared;
        for(auto e:original)pending.push_back(e);
        while(!pending.empty()){
            if(check)check();auto e=pending.back();pending.pop_back();
            if(!seen.insert(e.id()).second||!e.is_app())continue;
            if(e.decl().decl_kind()==Z3_OP_UNINTERPRETED&&declared.insert(e.decl().id()).second)decls.push_back(e.decl());
            for(auto a:e.args())pending.push_back(a);
        }
        std::ostringstream assertions;
        for(const auto& text:propagated){if(check)check();assertions<<"(assert "<<text<<")\n";}
        auto parsed=context.parse_string(assertions.str().c_str(),sorts,decls);
        if(parsed.size()!=propagated.size())throw std::runtime_error("invalid internal bound consequences");
        for(auto lemma:parsed){if(check)check();enriched.push_back(lemma);}
        }
        tree=std::make_unique<OmtBoundTree>(context,enriched,objective,minimize);
        // One refinement operation per node lets a complete finite partition
        // advance. Nodes without a partition can continue the same relaxation
        // state through refinement_pending rather than starting a new stage.
        OmtBoundRelaxationOptions options;options.retain_query=false;options.max_rounds=1;
        // Every original integer model gives integer monomial coordinates.
        // Retaining this information strengthens the necessary relaxation and
        // lets the same linear arithmetic theory certify partition leaves.
        options.integer_coordinates=true;
        // Propagated bounds help the tree directly. Feeding all redundant
        // bounds back into the closure's source pool multiplies equivalent
        // products and can obscure a short source-derived certificate.
        relaxation=std::make_unique<OmtBoundRelaxation>(context,original,objective,minimize,options);
        // A submitted proposal and its verified quadratic kernels belong to
        // this same immutable original source owner; preparation only enriches
        // the separate tree/relaxation inputs.
        if(this->options.certificates&&!certificate)certificate=std::make_unique<OmtBoundCertificate>(context,original,objective,minimize,this->options.certificate);
        tree->set_progress_callback([this](){publish_progress();});
        relaxation->set_progress_callback([this](){publish_progress();});
        prepared=true;
    }
    void add_certificate_stats(const OmtBoundCertificateStats& value) {
        auto& s=stats.certificate;
        s.candidates+=value.candidates;s.selected_templates+=value.selected_templates;
        s.used_templates+=value.used_templates;s.coefficient_checks+=value.coefficient_checks;
        s.coefficient_unknown+=value.coefficient_unknown;s.blocked_moves+=value.blocked_moves;
        s.violated_premises+=value.violated_premises;s.joint_violations+=value.joint_violations;
        s.verifications+=value.verifications;s.verification_failures+=value.verification_failures;
        s.cache_hits+=value.cache_hits;
        s.quadratic_kernel_checks+=value.quadratic_kernel_checks;
        s.quadratic_kernel_hits+=value.quadratic_kernel_hits;
        s.quadratic_kernel_bypasses+=value.quadratic_kernel_bypasses;
        s.quadratic_kernel_entries_max=std::max(s.quadratic_kernel_entries_max,value.quadratic_kernel_entries_max);
        s.quadratic_kernel_cells_max=std::max(s.quadratic_kernel_cells_max,value.quadratic_kernel_cells_max);
        s.quadratic_kernel_bytes_max=std::max(s.quadratic_kernel_bytes_max,value.quadratic_kernel_bytes_max);
        s.column_expansions+=value.column_expansions;s.core_columns+=value.core_columns;
        s.coefficient_retries+=value.coefficient_retries;s.syntax_cache_hits+=value.syntax_cache_hits;
        s.unique_premises+=value.unique_premises;s.objective_anchors+=value.objective_anchors;s.psd_forms+=value.psd_forms;
        s.planned_regions+=value.planned_regions;s.conflict_goals+=value.conflict_goals;
        s.verified_conflicts+=value.verified_conflicts;s.cover_attempts+=value.cover_attempts;
        s.restricted_master_variables_max=std::max(s.restricted_master_variables_max,value.restricted_master_variables_max);
        s.dual_checks+=value.dual_checks;s.dual_unknown+=value.dual_unknown;
        s.dual_verifications+=value.dual_verifications;s.dual_verification_failures+=value.dual_verification_failures;
        s.evaluation_separators+=value.evaluation_separators;
        s.partial_lift_separators+=value.partial_lift_separators;
        s.observations_complete+=value.observations_complete;s.observations_incomplete+=value.observations_incomplete;
        s.observations_partial+=value.observations_partial;
        s.observations_stale+=value.observations_stale;s.observations_derived+=value.observations_derived;
        s.priced_columns+=value.priced_columns;s.no_eligible_columns+=value.no_eligible_columns;
        s.active_capacity_stops+=value.active_capacity_stops;
        s.support_checks+=value.support_checks;s.support_unknown+=value.support_unknown;s.support_unsat+=value.support_unsat;
        s.support_replacements+=value.support_replacements;s.support_removed_columns+=value.support_removed_columns;
        s.support_capacity_increases+=value.support_capacity_increases;
        s.support_cuts+=value.support_cuts;s.seed_cuts+=value.seed_cuts;s.learned_cuts+=value.learned_cuts;
        s.duplicate_cuts+=value.duplicate_cuts;s.seed_zero_completed+=value.seed_zero_completed;
        s.cut_size_max=std::max(s.cut_size_max,value.cut_size_max);
        s.boundary_available+=value.boundary_available;s.repair_available+=value.repair_available;
        s.boundary_eligible+=value.boundary_eligible;s.repair_eligible+=value.repair_eligible;
        s.boundary_selected+=value.boundary_selected;s.repair_selected+=value.repair_selected;
        s.boundary_used+=value.boundary_used;s.repair_used+=value.repair_used;
        s.observation_scope_filtered+=value.observation_scope_filtered;
        s.observation_capacity_dropped+=value.observation_capacity_dropped;
        s.source_observations_available+=value.source_observations_available;s.source_observations_unavailable+=value.source_observations_unavailable;
        s.source_observations_resource_exhausted+=value.source_observations_resource_exhausted;s.source_observations_incomplete+=value.source_observations_incomplete;
        s.source_observations_eligible+=value.source_observations_eligible;s.source_observations_selected+=value.source_observations_selected;s.source_observations_used+=value.source_observations_used;
        s.native_observations_eligible+=value.native_observations_eligible;s.native_observations_selected+=value.native_observations_selected;s.native_observations_used+=value.native_observations_used;
        s.column_master_calls+=value.column_master_calls;s.column_pricing_calls+=value.column_pricing_calls;s.column_added+=value.column_added;
        s.column_seed_sets+=value.column_seed_sets;s.column_seed_duplicates+=value.column_seed_duplicates;s.column_obstructions+=value.column_obstructions;
        s.weighted_product_candidates_max=std::max(s.weighted_product_candidates_max,value.weighted_product_candidates_max);
        s.product_discovery_scans_max=std::max(s.product_discovery_scans_max,value.product_discovery_scans_max);
        s.product_discovery_limit_reached=std::max(s.product_discovery_limit_reached,value.product_discovery_limit_reached);
        s.quotient_builds+=value.quotient_builds;s.quotient_cache_hits+=value.quotient_cache_hits;
        s.quotient_build_microseconds+=value.quotient_build_microseconds;s.quotient_seed_covered+=value.quotient_seed_covered;
        s.quotient_rows_max=std::max(s.quotient_rows_max,value.quotient_rows_max);
        s.quotient_rank_max=std::max(s.quotient_rank_max,value.quotient_rank_max);
        s.quotient_equalities_max=std::max(s.quotient_equalities_max,value.quotient_equalities_max);
        s.quotient_cells_max=std::max(s.quotient_cells_max,value.quotient_cells_max);
        s.quotient_factor_builds+=value.quotient_factor_builds;
        s.quotient_project_calls+=value.quotient_project_calls;
        s.quotient_project_hits+=value.quotient_project_hits;
        s.quotient_project_bypasses+=value.quotient_project_bypasses;
        s.quotient_project_microseconds+=value.quotient_project_microseconds;
        s.quotient_cache_saturations+=value.quotient_cache_saturations;
        s.quotient_frame_failures+=value.quotient_frame_failures;
        s.quotient_factor_failures+=value.quotient_factor_failures;
        s.quotient_projection_failures+=value.quotient_projection_failures;
        s.quotient_recovery_failures+=value.quotient_recovery_failures;
        s.quotient_lift_failures+=value.quotient_lift_failures;
        s.quotient_bytes_max=std::max(s.quotient_bytes_max,value.quotient_bytes_max);
        s.quotient_cached_columns_max=std::max(s.quotient_cached_columns_max,value.quotient_cached_columns_max);
        s.quotient_projected_cells_max=std::max(s.quotient_projected_cells_max,value.quotient_projected_cells_max);
        s.quotient_projected_bytes_max=std::max(s.quotient_projected_bytes_max,value.quotient_projected_bytes_max);
    }
    bool certificate_node(const std::string& best,const z3::expr_vector& region,double seconds,
                          const OmtProofHandoffHints& current,const Checkpoint& check) {
        if(!certificate)return false;
        const bool source_gram = options.certificate.backend == OmtCertificateBackend::source_gram;
        if (!source_gram) certificate_hints.relaxation_values=relaxation_point;
        const auto& hints=source_gram?current:certificate_hints;
        const auto target=minimize?guarded_product_detail::decimal(best):mpz_class(-guarded_product_detail::decimal(best));
        auto consume=[&](const OmtBoundCertificateResult& value){
            add_certificate_stats(value.stats);
            if(!value.verified)return false;
            if(certificate_output)certificate_output(value.certificate_json);
            if(options.feedback)for(const auto& name:value.support_variables){
                auto& weight=feedback[name];if(weight!=UINT64_MAX)++weight;
            }
            if(options.feedback&&feedback_output)feedback_output(feedback);
            if(options.reuse&&std::find(certificate_records.begin(),certificate_records.end(),value.certificate_json)==certificate_records.end()){
                if(certificate_records.size()<64){certificate_records.push_back(value.certificate_json);certificate_lower_hints.push_back(value.infeasible_region?"conflict":value.integer_lower_bound);}
            }
            const bool closed=value.infeasible_region||guarded_product_detail::decimal(value.integer_lower_bound)>=target;
            if(closed)++stats.certificate_closed;
            // Tree closure checkpoints only if other open regions remain.
            if(!closed)publish_progress(true);
            return closed;
        };
        if(!pending_certificate.empty()){
            auto proposal=std::move(pending_certificate);pending_certificate.clear();
            if(check)check();
            // Submission metadata and its first verification do not close a
            // region. Rebuild the original source proof at actual activation.
            const auto checked=certificate->check_record(proposal,&region,check);
            if(consume(checked))return true;
        }
        if(options.reuse){
            // Every activation reconstructs the source/guard identity and the
            // exact polynomial certificate; serialized metadata cannot close a
            // region by itself. No solver result is imported across contexts.
            for(size_t at=0;at<certificate_records.size();++at){
                if(check)check();
                if(at<certificate_lower_hints.size()&&!certificate_lower_hints[at].empty()&&certificate_lower_hints[at]!="conflict"&&
                    guarded_product_detail::decimal(certificate_lower_hints[at])<target)continue;
                const auto cached=certificate->check_record(certificate_records[at],&region,check);
                if(cached.verified&&(cached.infeasible_region||guarded_product_detail::decimal(cached.integer_lower_bound)>=target))
                    return consume(cached);
            }
        }
        std::string attempt_key;
        if (source_gram) {
            // One global synthesis attempt per invocation. A later run
            // can use a new budget or source observations.
            if (!region.empty() || source_gram_attempted) return false;
            source_gram_attempted = true;
        } else {
            std::ostringstream key;
            key<<best<<'\n';
            for (auto assertion : region) key<<assertion<<'\n';
            key<<certificate_hint_fingerprint<<'\n';
            for (const auto& item : hints.relaxation_values)
                key<<std::quoted(item.first)<<' '<<std::quoted(item.second)<<'\n';
            key<<";\n";
            // New observations can guide another attempt at the same node.
            // This bounded memo only skips work. It proves no source fact.
            attempt_key = std::to_string(std::hash<std::string>{}(key.str()));
            if (!certificate_source_retryable && !certificate_attempts.insert(attempt_key).second)
                return false;
            if (certificate_attempts.size() > 256) certificate_attempts.clear();
        }
        OmtBoundCertificateResult value;
        try{
            if(!options.reuse)certificate=std::make_unique<OmtBoundCertificate>(context,original,objective,minimize,options.certificate);
            value=certificate->run(best,seconds,hints,&region,check);
        }catch(...){
            // An enclosing deadline/cancellation may use a different exception
            // type from the core's allowance. Interrupted work is not a fact
            // about this template cone and must remain retryable.
            if (!source_gram) certificate_attempts.erase(attempt_key);
            throw;
        }
        // A timed-out coefficient check is not a negative fact about the
        // template cone; later work on this same node may use a larger step.
        if (!source_gram && (certificate_source_retryable || value.resource_exhausted ||
                             value.stats.coefficient_unknown || value.stats.support_unknown ||
                             value.stats.dual_unknown))
            certificate_attempts.erase(attempt_key);
        return consume(value);
    }
    bool submit_certificate(const std::string& text,const Checkpoint& check) {
        if(check)check();
        if(!options.certificates||text.empty()||text.size()>4*1024*1024)return false;
        if(!pending_certificate.empty())return pending_certificate==text;
        if(!certificate)certificate=std::make_unique<OmtBoundCertificate>(context,original,objective,minimize,options.certificate);
        // No caller-provided guard or source projection can weaken the root.
        const auto checked=certificate->check_record(text,nullptr,check);
        add_certificate_stats(checked.stats);
        if(check)check();
        if(!checked.verified)return false;
        pending_certificate=text;return true;
    }
    void prepare(const Checkpoint& check) {
        if(prepared)return;
        // Keep this set stable across new search scores, so strengthening
        // cannot accidentally invalidate previously closed regions.
        auto factors=derive_omt_factor_consequences(context,original,{},check);
        z3::expr_vector consequences(context),bounded(context);
        for(auto e:original)bounded.push_back(e);
        for(auto lemma:factors.lemmas){consequences.push_back(lemma);bounded.push_back(lemma);}
        auto result=derive_omt_bounds(context,bounded,objective,{},check,512);
        stats.propagation_updates=result.stats.updates;
        stats.propagation_lemmas=result.lemmas.size();
        stats.factor_lemmas=factors.lemmas.size();
        stats.factor_cancellations=factors.stats.cancellations;
        for(auto lemma:result.lemmas)consequences.push_back(lemma);
        propagated.clear();for(auto lemma:consequences)propagated.push_back(lemma.to_string());
        finish_preparation(check,&consequences);
    }
    OmtUnifiedProofResult run(const std::string& best,double seconds,const OmtProofHandoffHints& hints,
                              const Checkpoint& external) {
        const auto began=Clock::now();OmtUnifiedProofResult result;
        auto elapsed=[&](){return std::chrono::duration<double>(Clock::now()-began).count();};
        auto remaining=[&](){return seconds-elapsed();};
        auto check=[&](){if(external)external();if(!(remaining()>0))throw Exhausted{};};
        try {
            check();prepare(check);
            source_gram_attempted = false;
            if(options.certificates&&!hints.relaxation_values.empty())relaxation_point=hints.relaxation_values;
            if (options.certificates && options.certificate.backend != OmtCertificateBackend::source_gram) {
                // The ranking backends attach the current relaxation point
                // to their per-run copy. Gram reads the immutable search hints.
                certificate_hints=hints;
                uint64_t fingerprint=UINT64_C(1469598103934665603);
                certificate_source_retryable=false;
                auto token=[&](const std::string& text){check();for(unsigned char ch:text){fingerprint^=ch;fingerprint*=UINT64_C(1099511628211);}fingerprint^=255;fingerprint*=UINT64_C(1099511628211);};
                auto point=[&](const std::map<std::string,std::string>& values){for(const auto& item:values){token(item.first);token(item.second);}token(";");};
                auto source=[&](const OmtProofSourceObservation&s){
                    token("source-observation");token(s.status);token(s.role);token(s.reason);point(s.values);
                    for(const auto&v:s.boolean_values){token(v.first);token(v.second?"true":"false");}token("source-bool-end");
                    for(const auto&p:s.provenance){token(p.first);token(p.second.method);token(p.second.native_name);token(p.second.native_binding_preserved?"true":"false");}token("source-provenance-end");
                    token(s.source_objective_available?"true":"false");token(s.source_objective);token(s.native_objective_available?"true":"false");token(s.native_objective);
                    for(bool value:{s.source_formula_checked,s.source_formula_satisfied,s.native_formula_checked,s.native_formula_satisfied,s.objective_agreement_checked,s.objective_agrees})token(value?"true":"false");
                    if(s.status=="resource_exhausted")certificate_source_retryable=true;
                    token("source-observation-end");
                };
                point(hints.variable_values);for(const auto& value:hints.variable_pressure){token(value.first);token(std::to_string(value.second));}
                for(const auto&value:hints.variable_boolean_values){token(value.first);token(value.second?"true":"false");}
                source(hints.incumbent_source_observation);
                for(const auto& value:hints.support_points)point(value);
                auto frame=[&](const OmtProofFrame&move){
                    point(move.values);token(move.objective_gain);for(const auto&name:move.changed_variables)token(name);
                    token(move.metadata_present?"metadata":"legacy");token(move.kind);token(std::to_string(move.sequence));
                    token(std::to_string(move.episode));token(move.native_objective);token(move.incumbent_at_capture);
                    for(const auto&value:move.boolean_values){token(value.first);token(value.second?"true":"false");}
                    source(move.source_observation);
                    token("frame-end");
                };
                for(const auto&move:hints.blocked_moves)frame(move);
                token("repair-bank");for(const auto&move:hints.repair_states)frame(move);
                certificate_hint_fingerprint=fingerprint;
            }
            const auto probe=[&](const z3::expr_vector& scope,const z3::expr_vector& region,
                                 double allowance,unsigned depth)->OmtBoundNodeResult{
                check();(void)scope;(void)depth;
                if(options.certificates&&options.certificate.selection!=OmtCertificateSelection::relaxation
                    &&certificate_node(best,region,std::min(allowance,remaining()),hints,check))return true;
                ++stats.relaxation_calls;
                auto relaxed=relaxation->run(best,std::min(allowance,remaining()),hints,&region,check);
                stats.relaxation_checks+=relaxed.queries;stats.refinements+=relaxed.refinements;
                stats.cuts=std::max(stats.cuts,relaxed.cuts);
                stats.integer_cuts=std::max(stats.integer_cuts,relaxed.integer_cuts);
                stats.psd_cuts=std::max(stats.psd_cuts,relaxed.psd_cuts);
                relaxation_point=relaxed.relaxation_values;
                if(relaxed.answer==z3::unsat){++stats.relaxation_closed;return true;}
                if(relaxed.source_candidate_available&&relaxed.source_model){
                    OmtBoundNodeResult candidate;candidate.answer=z3::sat;
                    candidate.model=std::move(relaxed.source_model);
                    ++stats.relaxation_source_candidates;
                    return candidate; // Tree independently rechecks the complete node scope.
                }
                // Missing relaxation coordinates use the certificate's existing
                // structural fallback within this same remaining allowance.
                if(options.certificates&&options.certificate.selection==OmtCertificateSelection::relaxation
                    &&certificate_node(best,region,std::min(allowance,remaining()),hints,check))return true;
                OmtBoundNodeResult pending;
                pending.refinement_pending=relaxed.refinement_pending;
                return pending;
            };
            auto answer=tree->run(best,remaining(),&hints,probe);check();
            result.answer=answer.answer;result.model=std::move(answer.model);result.reason=answer.reason;
            stats.tree=answer.stats;
        }catch(const Exhausted&){result.reason="unified proof allowance exhausted";}
        if(tree)stats.tree=tree->stats();
        result.seconds=elapsed();result.stats=stats;result.search_feedback=feedback;
        result.bound_certificates=certificate_records;return result;
    }
    std::string snapshot() const {
        if(!prepared)return {};
        const auto value=tree->snapshot();std::ostringstream out;
        out<<"OMT_UNIFIED_BOUND 6\n"<<std::quoted(identity)<<'\n'<<propagated.size()<<'\n';
        for(const auto& lemma:propagated)out<<std::quoted(lemma)<<'\n';
        out<<stats.propagation_updates<<' '<<stats.propagation_lemmas<<' '
            <<stats.factor_lemmas<<' '<<stats.factor_cancellations<<'\n';
        const auto points=relaxation->support_points();out<<points.size()<<'\n';
        for(const auto& point:points){
            out<<point.size()<<'\n';
            for(const auto& item:point)out<<std::quoted(item.first)<<' '<<std::quoted(item.second)<<'\n';
            if(out.tellp()>std::streamoff(max_snapshot))return {};
        }
        out<<std::quoted(value.formula_signature)<<'\n'<<std::quoted(value.root_best)<<' '
            <<std::quoted(value.last_best)<<' '<<value.initialized<<'\n';
        OmtBoundTreeRegion root;root.intervals=value.root_domains;write_region(out,root);
        for(const auto* regions:{&value.pending,&value.closed}){
            out<<regions->size()<<'\n';for(const auto& region:*regions){
                write_region(out,region);if(out.tellp()>std::streamoff(max_snapshot))return {};
            }
            if(out.tellp()>std::streamoff(max_snapshot))return {};
        }
        const auto& s=value.stats;
        out<<s.nodes<<' '<<s.leaves<<' '<<s.closed<<' '<<s.splits<<' '<<s.oracle_calls<<' '
            <<s.cache_hits<<' '<<s.restarts<<' '<<s.leaf_solver_checks<<' '
            <<s.residual_propagation_closed<<'\n';
        out<<certificate_records.size()<<'\n';
        for(const auto& record:certificate_records){out<<std::quoted(record)<<'\n';if(out.tellp()>std::streamoff(max_snapshot))return {};}
        out<<certificate_lower_hints.size()<<'\n';for(const auto& value:certificate_lower_hints)out<<std::quoted(value)<<'\n';
        out<<feedback.size()<<'\n';for(const auto& item:feedback)out<<std::quoted(item.first)<<' '<<item.second<<'\n';
        auto text=out.str();return text.size()<=max_snapshot?text:std::string();
    }
    bool restore(const std::string& text) {
        if(text.empty()||text.size()>max_snapshot)return false;
        try{
            std::istringstream in(text);std::string magic,key;unsigned version;size_t count;
            if(!(in>>magic>>version>>std::quoted(key)>>count)||magic!="OMT_UNIFIED_BOUND"||(version!=4&&version!=5&&version!=6)
                ||key!=identity||count>1024)return false;
            std::vector<std::string> lemmas(count);
            for(auto& lemma:lemmas)if(!(in>>std::quoted(lemma)))return false;
            uint64_t updates,interval_count,factor_count,cancellations;
            if(!(in>>updates>>interval_count>>factor_count>>cancellations)
                ||interval_count>lemmas.size()||factor_count!=lemmas.size()-interval_count)return false;
            if(!(in>>count)||count>64)return false;
            std::vector<OmtBoundRelaxation::SupportPoint> points(count);
            for(auto& point:points){
                size_t width;if(!(in>>width)||width>1024)return false;
                for(size_t i=0;i<width;++i){
                    std::string variable,value;
                    if(!(in>>std::quoted(variable)>>std::quoted(value))||value.size()>4096)return false;
                    if(!point.emplace(std::move(variable),std::move(value)).second)return false;
                }
            }
            OmtBoundTreeSnapshot value;
            if(!(in>>std::quoted(value.formula_signature)>>std::quoted(value.root_best)
                 >>std::quoted(value.last_best)>>value.initialized))return false;
            OmtBoundTreeRegion root;if(!read_region(in,root))return false;value.root_domains=std::move(root.intervals);
            for(auto* regions:{&value.pending,&value.closed}){
                if(!(in>>count)||count>200000)return false;regions->resize(count);
                for(auto& region:*regions)if(!read_region(in,region))return false;
            }
            auto& s=value.stats;
            if(!(in>>s.nodes>>s.leaves>>s.closed>>s.splits>>s.oracle_calls>>s.cache_hits>>s.restarts
                 >>s.leaf_solver_checks>>s.residual_propagation_closed))return false;
            std::vector<std::string> records,lower_hints;std::map<std::string,uint64_t> restored_feedback;
            if(version>=5){
                if(!(in>>count)||count>64)return false;records.resize(count);
                for(auto& record:records)if(!(in>>std::quoted(record))||record.size()>4*1024*1024)return false;
                if(version>=6){
                    if(!(in>>count)||count!=records.size())return false;lower_hints.resize(count);
                    for(auto& value:lower_hints){if(!(in>>std::quoted(value)))return false;if(value!="conflict")guarded_product_detail::decimal(value);}
                }else lower_hints.resize(records.size());
                if(!(in>>count)||count>8192)return false;
                for(size_t i=0;i<count;++i){std::string name;uint64_t weight;
                    if(!(in>>std::quoted(name)>>weight)||name.size()>4096||!restored_feedback.emplace(name,weight).second)return false;}
            }
            in>>std::ws;if(!in.eof())return false;
            propagated=std::move(lemmas);finish_preparation({});
            relaxation->restore_support_points(points);
            if(!tree->restore(value)){prepared=false;tree.reset();relaxation.reset();return false;}
            stats.propagation_updates=updates;stats.propagation_lemmas=interval_count;
            stats.factor_lemmas=factor_count;stats.factor_cancellations=cancellations;
            if(options.certificates&&options.reuse){certificate_records=std::move(records);certificate_lower_hints=std::move(lower_hints);}
            if(options.certificates&&options.feedback)feedback=std::move(restored_feedback);
            ++stats.restores;return true;
        }catch(const std::exception&){prepared=false;tree.reset();relaxation.reset();return false;}
    }
};
OmtUnifiedProof::OmtUnifiedProof(z3::context& c,const z3::expr_vector& h,const z3::expr& o,bool m,const OmtUnifiedProofOptions& options)
    :impl_(std::make_unique<Impl>(c,h,o,m,options)){}
OmtUnifiedProof::~OmtUnifiedProof()=default;
OmtUnifiedProofResult OmtUnifiedProof::run(const std::string& b,double s,const OmtProofHandoffHints& h,const Checkpoint& c){return impl_->run(b,s,h,c);}
void OmtUnifiedProof::set_progress_callback(Progress p){impl_->progress=std::move(p);}
void OmtUnifiedProof::set_certificate_callback(Certificate p){impl_->certificate_output=std::move(p);}
void OmtUnifiedProof::set_feedback_callback(Feedback p){impl_->feedback_output=std::move(p);}
bool OmtUnifiedProof::submit_certificate(const std::string& text,const Checkpoint& check){return impl_->submit_certificate(text,check);}
std::string OmtUnifiedProof::snapshot()const{return impl_->snapshot();}
bool OmtUnifiedProof::restore(const std::string& s){return impl_->restore(s);}
std::map<std::string,uint64_t> OmtUnifiedProof::search_feedback()const{return impl_->feedback;}
} // namespace nia
