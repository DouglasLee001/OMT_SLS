#include "nia_frontend.h"
#include "nia_omt_unified_proof.h"
#include "nia_omt_proof_trace.h"
#include <chrono>
#include <cerrno>
#include <cmath>
#include <cstdlib>
#include <dlfcn.h>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <set>
#include <sstream>
#include <unistd.h>

namespace nia { namespace embedded {
namespace {
struct ProofQueryExpired : std::runtime_error {
    ProofQueryExpired():std::runtime_error("proof-query allowance exhausted during certificate verification"){}
};
std::string json(const std::string& text) {
    std::ostringstream out;out<<'"';
    for(unsigned char ch:text){
        if(ch=='"'||ch=='\\')out<<'\\'<<char(ch);
        else if(ch<32)out<<"\\u"<<std::hex<<std::setw(4)<<std::setfill('0')<<unsigned(ch)<<std::dec;
        else out<<char(ch);
    }
    out<<'"';return out.str();
}
std::string loaded_library() {
    Dl_info info{};
    if(dladdr(reinterpret_cast<void*>(Z3_get_version),&info)&&info.dli_fname)
        return std::filesystem::canonical(info.dli_fname).string();
    return {};
}
bool aliases(const std::string& a,const std::string& b) {
    if(a.empty()||b.empty())return false;
    std::error_code error;
    return std::filesystem::weakly_canonical(a)==std::filesystem::weakly_canonical(b)||
        (std::filesystem::equivalent(a,b,error)&&!error);
}
void atomic_receipt(const std::string& path,const std::string& text) {
    // A fresh temporary inode and no-replace hard-link publish prevent both
    // truncated receipts and overwriting a retained attempt/input via aliases.
    std::string pattern=path+".tmp.XXXXXX";std::vector<char> name(pattern.begin(),pattern.end());name.push_back('\0');
    int descriptor=::mkstemp(name.data());if(descriptor<0)throw std::runtime_error("cannot stage query identity receipt");
    const std::string temporary=name.data();
    try{
        size_t offset=0;while(offset<text.size()){
            auto written=::write(descriptor,text.data()+offset,text.size()-offset);
            if(written<0&&errno==EINTR)continue;
            if(written<=0)throw std::runtime_error("cannot write query identity receipt");offset+=size_t(written);
        }
        if(::fsync(descriptor)!=0)throw std::runtime_error("cannot sync query identity receipt");
        if(::close(descriptor)!=0){descriptor=-1;throw std::runtime_error("cannot close query identity receipt");}descriptor=-1;
        if(::link(temporary.c_str(),path.c_str())!=0)throw std::runtime_error("query identity receipt already exists or cannot be published");
        ::unlink(temporary.c_str());
    }catch(...){if(descriptor>=0)::close(descriptor);::unlink(temporary.c_str());throw;}
}
z3::expr parse_objective(z3::context& context,const z3::expr_vector& hard,const std::string& text) {
    z3::func_decl_vector declarations(context);z3::sort_vector sorts(context);
    std::vector<z3::expr> pending;std::set<unsigned> seen,declared;
    for(auto e:hard)pending.push_back(e);
    while(!pending.empty()){
        auto e=pending.back();pending.pop_back();if(!seen.insert(e.id()).second||!e.is_app())continue;
        if(e.decl().decl_kind()==Z3_OP_UNINTERPRETED&&declared.insert(e.decl().id()).second)declarations.push_back(e.decl());
        for(auto a:e.args())pending.push_back(a);
    }
    auto parsed=context.parse_string(("(assert (= "+text+" "+text+"))").c_str(),sorts,declarations);
    if(parsed.size()!=1||!parsed[0].is_eq()||parsed[0].num_args()!=2||!parsed[0].arg(0).is_int()
        ||!z3::eq(parsed[0].arg(0),parsed[0].arg(1)))throw std::invalid_argument("objective metadata does not parse in the saved query");
    return parsed[0].arg(0);
}
}
int run_proof_query_cli(int argc,char* argv[]) {
    const auto began=std::chrono::steady_clock::now();
    auto elapsed=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-began).count();};
    std::string path,mode="unified",objective_text,bound,direction="min",telemetry_path,incumbent_path,trace_path,certificate_path,certificate_input;
    OmtUnifiedProofOptions proof_options;
    double timeout=30;unsigned seed=1,solver_seed=1;
    std::string status="error",reason;bool metadata_used=false,source_sat_validated=false,telemetry_allowed=false;
    OmtUnifiedProofStats stats;
    OmtBoundCertificateResult certificate_result;
    std::map<std::string,std::string> relaxation_values;
    std::string relaxation_answer;
    std::string observation_scope="combined";
    bool observation_scope_given=false;
    std::string certificate_backend="ihs",certificate_catalog="truncated";
    std::string certificate_selector="trajectory";
    bool certificate_algorithm_given=false;
    bool certificate_input_verified=false;
    bool relaxation_observation_available=false;
    bool source_incumbent_observation_available=false;
    size_t blocked_move_observations=0,repair_state_observations=0;
    size_t source_boundary_observations=0,source_repair_observations=0;
    int code=0;
    try {
        for(int i=1;i<argc;++i){
            std::string arg=argv[i];auto value=[&](const std::string& prefix){return arg.substr(prefix.size());};
            if(arg=="--unified-proof-query"){
                if(++i==argc)throw std::invalid_argument("--unified-proof-query requires an SMT2 file");path=argv[i];
            } else if(arg.rfind("--proof-mode=",0)==0)mode=value("--proof-mode=");
            else if(arg.rfind("--timeout=",0)==0){
                auto text=value("--timeout=");size_t used=0;timeout=std::stod(text,&used);
                if(used!=text.size()||!std::isfinite(timeout)||timeout<=0||timeout>86400)
                    throw std::invalid_argument("invalid proof timeout");
            }else if(arg.rfind("--seed=",0)==0){
                auto text=value("--seed=");size_t used=0;auto number=std::stoul(text,&used);
                if(used!=text.size()||number>UINT_MAX)throw std::invalid_argument("invalid seed");seed=unsigned(number);
            }else if(arg.rfind("--objective=",0)==0)objective_text=value("--objective=");
            else if(arg.rfind("--bound=",0)==0)bound=value("--bound=");
            else if(arg.rfind("--direction=",0)==0)direction=value("--direction=");
            else if(arg.rfind("--telemetry=",0)==0)telemetry_path=value("--telemetry=");
            else if(arg.rfind("--incumbent=",0)==0)incumbent_path=value("--incumbent=");
            else if(arg.rfind("--proof-trace=",0)==0)trace_path=value("--proof-trace=");
            else if(arg.rfind("--certificate-output=",0)==0)certificate_path=value("--certificate-output=");
            else if(arg.rfind("--certificate-input=",0)==0)certificate_input=value("--certificate-input=");
            else if(arg.rfind("--proof-certificate=",0)==0){
                auto selection=value("--proof-certificate=");proof_options.certificates=selection!="off";
                certificate_selector=selection;
                if(selection=="structural")proof_options.certificate.selection=OmtCertificateSelection::structural;
                else if(selection=="random")proof_options.certificate.selection=OmtCertificateSelection::random;
                else if(selection=="relaxation")proof_options.certificate.selection=OmtCertificateSelection::relaxation;
                else if(selection=="trajectory"||selection=="off")proof_options.certificate.selection=OmtCertificateSelection::trajectory;
                else throw std::invalid_argument("invalid certificate selector");
            }
            else if(arg.rfind("--proof-observation-scope=",0)==0){
                observation_scope=value("--proof-observation-scope=");observation_scope_given=true;
                if(observation_scope=="incumbent")proof_options.certificate.observation_scope=OmtCertificateObservationScope::incumbent;
                else if(observation_scope=="boundary")proof_options.certificate.observation_scope=OmtCertificateObservationScope::boundary;
                else if(observation_scope=="repair")proof_options.certificate.observation_scope=OmtCertificateObservationScope::repair;
                else if(observation_scope=="combined")proof_options.certificate.observation_scope=OmtCertificateObservationScope::combined;
                else throw std::invalid_argument("invalid observation scope");
            }
            else if(arg.rfind("--proof-certificate-backend=",0)==0){
                certificate_backend=value("--proof-certificate-backend=");certificate_algorithm_given=true;
                if(certificate_backend=="ihs")proof_options.certificate.backend=OmtCertificateBackend::support_ihs;
                else if(certificate_backend=="columns")proof_options.certificate.backend=OmtCertificateBackend::column_generation;
                else if(certificate_backend=="gram"){
                    proof_options.certificate.backend=OmtCertificateBackend::source_gram;
                    proof_options.certificate.max_candidates=12288;proof_options.certificate.max_templates=256;
                }
                else throw std::invalid_argument("invalid certificate backend");
            }
            else if(arg.rfind("--proof-certificate-catalog=",0)==0){
                certificate_catalog=value("--proof-certificate-catalog=");certificate_algorithm_given=true;
                if(certificate_catalog=="truncated")proof_options.certificate.catalog=OmtCertificateCatalog::truncated;
                else if(certificate_catalog=="factory")proof_options.certificate.catalog=OmtCertificateCatalog::complete_factory;
                else throw std::invalid_argument("invalid certificate catalog");
            }
            else if(arg.rfind("--proof-certificate-reuse=",0)==0){
                const auto reuse=value("--proof-certificate-reuse=");certificate_algorithm_given=true;
                if(reuse!="on"&&reuse!="off")throw std::invalid_argument("invalid certificate reuse control");
                proof_options.reuse=reuse=="on";
                proof_options.certificate.cache_verified_quadratics=proof_options.reuse;
                proof_options.certificate.reuse=proof_options.reuse;
            }
            else throw std::invalid_argument("unknown proof-query option: "+arg);
        }
        proof_options.certificate.seed=seed;
        if(observation_scope=="incumbent"&&certificate_backend!="gram")
            throw std::invalid_argument("incumbent-only observations require the source Gram backend");
        if(certificate_backend=="gram"){
            if(!OmtBoundCertificate::source_gram_available())throw std::invalid_argument("source Gram backend requires a public SoPlex build");
            if(proof_options.certificate.selection!=OmtCertificateSelection::structural&&proof_options.certificate.selection!=OmtCertificateSelection::trajectory)
                throw std::invalid_argument("source Gram requires structural or trajectory selection");
            if(certificate_catalog!="truncated")throw std::invalid_argument("source Gram uses its dynamic source catalog");
            certificate_catalog="dynamic_source_gram";
        }
        if(observation_scope_given&&mode!="certificate"&&!(mode=="unified"&&proof_options.certificates))
            throw std::invalid_argument("observation scope requires certificate synthesis");
        if(certificate_algorithm_given&&mode!="certificate"&&!(mode=="unified"&&proof_options.certificates))
            throw std::invalid_argument("certificate backend/catalog requires certificate synthesis");
        if(!certificate_input.empty()&&mode!="certificate"&&!(mode=="unified"&&proof_options.certificates))
            throw std::invalid_argument("certificate input requires certificate mode or enabled unified certificates");
        if(path.empty()||(mode!="default"&&mode!="unified"&&mode!="certificate"&&mode!="relaxation")||(direction!="min"&&direction!="max"))
            throw std::invalid_argument("expected query file, proof-mode=default|unified|certificate|relaxation, direction=min|max");
        if(mode=="default"&&(!trace_path.empty()||proof_options.certificates||!certificate_path.empty()))
            throw std::invalid_argument("certificate/trace inputs require a certificate-capable proof mode");
        std::vector<std::string> outputs{certificate_path,telemetry_path};
        if(!telemetry_path.empty()){outputs.push_back(telemetry_path+".startup.json");outputs.push_back(telemetry_path+".plan.json");}
        for(size_t i=0;i<outputs.size();++i)if(!outputs[i].empty()){
            for(const auto& input:{path,incumbent_path,trace_path,certificate_input})if(aliases(outputs[i],input))
                throw std::invalid_argument("query output or derived receipt conflicts with input");
            for(size_t j=0;j<i;++j)if(aliases(outputs[i],outputs[j]))
                throw std::invalid_argument("query outputs or derived receipts conflict");
        }
        telemetry_allowed=!telemetry_path.empty();
        solver_seed=mode=="certificate"?0:seed;
        auto identity=[&](const OmtBoundCertificateProgress* progress){
            std::ostringstream record;record<<std::setprecision(17)
                <<"{\"schema\":"<<json(progress?"omt-proof-query-plan-v1":"omt-proof-query-startup-v1")
                <<",\"state\":"<<json(progress?"planned":"started")<<",\"arguments\":[";
            for(int i=1;i<argc;++i){if(i>1)record<<',';record<<json(argv[i]);}
            record<<"],\"mode\":"<<json(mode)<<",\"query\":"<<json(path)<<",\"trace\":"<<json(trace_path)
                <<",\"certificate_input\":"<<json(certificate_input)
                <<",\"objective\":"<<json(objective_text)<<",\"bound\":"<<json(bound)<<",\"direction\":"<<json(direction)
                <<",\"certificate_selector\":"<<json(certificate_selector)<<",\"certificate_backend\":"<<json(certificate_backend)
                <<",\"certificate_catalog\":"<<json(certificate_catalog)<<",\"selector_seed\":"<<seed<<",\"solver_seed\":"<<solver_seed
                <<",\"certificate_reuse\":"<<(proof_options.reuse?"true":"false")
                <<(certificate_backend=="gram"?",\"source_gram_column_limit\":12288,\"source_gram_record_term_limit\":256":"")
                <<",\"timeout_seconds\":"<<timeout<<",\"observation_scope\":"<<json(observation_scope)
                <<",\"observation_capacity\":"<<proof_options.certificate.max_observations
                <<",\"observation_coordinate_policy\":\"source_when_available_otherwise_native\""
                <<",\"loaded_library_path\":"<<json(loaded_library())<<",\"seconds\":"<<elapsed()
                <<",\"bound_metadata_used\":"<<(metadata_used?"true":"false")<<",\"proof_verified\":false"
                <<",\"pool_state\":"<<json(progress?progress->pool_state:"not_built");
            if(progress)record<<",\"actual_pool_complete\":true,\"candidate_pool_fingerprint\":"<<json(progress->candidate_pool_fingerprint)
                <<",\"planned_regions\":"<<progress->planned_regions;
            record<<"}\n";return record.str();
        };
        if(telemetry_allowed)atomic_receipt(telemetry_path+".startup.json",identity(nullptr));
        z3::set_param("smt.random_seed",std::to_string(solver_seed).c_str());
        z3::set_param("sat.random_seed",std::to_string(solver_seed).c_str());
        z3::context context;auto original=context.parse_file(path.c_str());
        z3::check_result answer=z3::unknown;std::unique_ptr<z3::model> model;
        if(mode=="default") {
            z3::solver solver(context);solver.add(original);solver.set("random_seed",seed);
            const double remaining=timeout-elapsed();
            if(remaining>0){solver.set("timeout",unsigned(std::max(1.,1000*remaining)));answer=solver.check();
                if(answer==z3::sat)model=std::make_unique<z3::model>(solver.get_model());
                if(answer==z3::unknown)reason=solver.reason_unknown();}
        } else {
            z3::expr_vector hard(context);z3::expr objective=context.int_val(0);
            std::string best="1";bool minimize=true;
            if(!objective_text.empty()&&!bound.empty()){
                try{
                    auto requested=parse_objective(context,original,objective_text);
                    auto limit=context.int_val(bound.c_str());
                    auto strict=direction=="min"?requested<limit:requested>limit;
                    const auto canonical_strict=strict.simplify();
                    for(unsigned i=0;i<original.size();++i){
                        // SMT-LIB reparses a printed negative numeral as a
                        // unary-minus expression. Compare exact Z3-normalized
                        // formulas so this harmless syntax change cannot lose
                        // verified min/max bound metadata. No solver guess is
                        // used to identify or remove the strict assertion.
                        if(!metadata_used&&(z3::eq(original[i],strict)||z3::eq(original[i].simplify(),canonical_strict)))metadata_used=true;
                        else hard.push_back(original[i]);
                    }
                    if(metadata_used){objective=requested;best=bound;minimize=direction=="min";}
                }catch(const z3::exception&){metadata_used=false;}
                catch(const std::invalid_argument&){metadata_used=false;}
            }
            if(!metadata_used){hard.resize(0);for(auto e:original)hard.push_back(e);}
            // Without verified metadata, use the identity strict bound 0<1;
            // the original saved SAT/UNSAT task is never strengthened by a guess.
            OmtProofHandoffHints hints;
            if(!incumbent_path.empty()){
                std::ifstream input(incumbent_path);std::string line;
                if(!input)throw std::invalid_argument("cannot read incumbent support points");
                while(std::getline(input,line)){
                    const auto at=line.find('\t');if(at==std::string::npos)continue;
                    const auto value=line.substr(at+1);
                    if(!value.empty()&&value.size()<2048&&value.find_first_not_of("-0123456789")==std::string::npos)
                        hints.variable_values.emplace(line.substr(0,at),value);
                }
            }
            if(!trace_path.empty()){
                if(std::filesystem::file_size(trace_path)>16*1024*1024)throw std::invalid_argument("advisory proof trace size cap");
                std::ifstream input(trace_path,std::ios::binary);
                std::ostringstream content;content<<input.rdbuf();OmtProofTrace trace;
                if(!input||!parse_omt_proof_trace(content.str(),trace))throw std::invalid_argument("invalid advisory proof trace");
                if(!metadata_used||trace.direction!=direction||trace.incumbent!=best||
                    !z3::eq(parse_objective(context,original,trace.objective),objective))
                    throw std::invalid_argument("proof trace objective/direction/incumbent mismatch");
                hints=std::move(trace.hints);
            }
            relaxation_observation_available=!hints.relaxation_values.empty();
            blocked_move_observations=hints.blocked_moves.size();
            repair_state_observations=hints.repair_states.size();
            source_incumbent_observation_available=hints.incumbent_source_observation.status=="available";
            for(const auto&frame:hints.blocked_moves)source_boundary_observations+=frame.source_observation.status=="available";
            for(const auto&frame:hints.repair_states)source_repair_observations+=frame.source_observation.status=="available";
            auto certificate_checkpoint=[&](){if(elapsed()>=timeout)throw ProofQueryExpired{};};
            std::string submitted_record;
            if(!certificate_input.empty()){
                if(!metadata_used)throw std::invalid_argument("certificate input requires exact strict-bound metadata");
                certificate_checkpoint();
                if(std::filesystem::file_size(certificate_input)>4*1024*1024)
                    throw std::invalid_argument("certificate input size cap");
                std::ifstream input(certificate_input,std::ios::binary);
                std::ostringstream content;content<<input.rdbuf();
                if(!input)throw std::invalid_argument("cannot read certificate input");
                submitted_record=content.str();certificate_checkpoint();
            }
            if(mode=="relaxation"){
                if(!metadata_used)throw std::invalid_argument("relaxation replay requires exact strict-bound metadata");
                OmtBoundRelaxationOptions options;options.max_rounds=1;options.integer_coordinates=true;options.retain_query=false;
                OmtBoundRelaxation proof(context,hard,objective,minimize,options);
                auto result=proof.run(best,std::max(0.,timeout-elapsed()),hints);
                relaxation_values=std::move(result.relaxation_values);reason=result.reason;
                relaxation_answer=result.answer==z3::unsat?"unsat":result.answer==z3::sat?"sat":"unknown";
                stats.relaxation_checks=result.queries;stats.refinements=result.refinements;
                stats.cuts=result.cuts;stats.integer_cuts=result.integer_cuts;stats.psd_cuts=result.psd_cuts;
                if(result.answer==z3::unsat)answer=z3::unsat;
                else if(result.source_candidate_available&&result.source_model){answer=z3::sat;model=std::move(result.source_model);}
            }else if(mode=="certificate"){
                if(!metadata_used)throw std::invalid_argument("certificate replay requires exact strict-bound metadata");
                proof_options.certificate.record_pricing_trace=true;
                if(telemetry_allowed)proof_options.certificate.progress_callback=[&](const OmtBoundCertificateProgress& progress){
                    atomic_receipt(telemetry_path+".plan.json",identity(&progress));
                };
                OmtBoundCertificate proof(context,hard,objective,minimize,proof_options.certificate);
                if(certificate_input.empty())certificate_result=proof.run(best,std::max(0.,timeout-elapsed()),hints);
                else {
                    certificate_result=proof.check_record(submitted_record,nullptr,certificate_checkpoint);
                    certificate_input_verified=certificate_result.verified;
                }
                reason=certificate_result.reason;stats.certificate=certificate_result.stats;
                if(certificate_result.verified){
                    mpz_class normalized(best);if(!minimize)normalized=-normalized;
                    if(certificate_result.infeasible_region||mpz_class(certificate_result.integer_lower_bound)>=normalized)answer=z3::unsat;
                    if(!certificate_path.empty()){
                        std::ofstream file(certificate_path,std::ios::binary|std::ios::trunc);
                        if(!file||!(file<<certificate_result.certificate_json<<'\n'))throw std::runtime_error("cannot write bound certificate");
                    }
                }
            }else{
                OmtUnifiedProof proof(context,hard,objective,minimize,proof_options);
                if(!certificate_input.empty())certificate_input_verified=proof.submit_certificate(submitted_record,certificate_checkpoint);
                if(!certificate_path.empty())proof.set_certificate_callback([&](const std::string& record){
                    std::ofstream file(certificate_path,std::ios::app);
                    if(!file||!(file<<record<<'\n'))throw std::runtime_error("cannot write bound certificate");
                });
                auto result=proof.run(best,std::max(0.,timeout-elapsed()),hints);
                answer=result.answer;model=std::move(result.model);reason=result.reason;stats=result.stats;
            }
        }
        if(answer==z3::sat){
            source_sat_validated=bool(model);
            if(model)for(auto e:original)if(!model->eval(e,true).is_true()){source_sat_validated=false;break;}
            if(!source_sat_validated){answer=z3::unknown;reason="source SAT model failed complete saved-query validation";}
        }
        if(elapsed()>=timeout){
            answer=z3::unknown;source_sat_validated=false;certificate_result.verified=false;
            certificate_result.infeasible_region=false;relaxation_values.clear();
            reason="result missed the proof-query allowance";
        }
        status=answer==z3::unsat?"unsat":answer==z3::sat?"sat":"unknown";
    }catch(const ProofQueryExpired& error){status="unknown";reason=error.what();certificate_input_verified=false;certificate_result.verified=false;}
    catch(const z3::exception& error){reason=error.msg();code=2;}
    catch(const std::exception& error){reason=error.what();code=2;}
    std::ostringstream out;out<<std::setprecision(12)
        <<"{\"status\":"<<json(status)<<",\"mode\":"<<json(mode)<<",\"reason\":"<<json(reason)
        <<",\"seconds\":"<<elapsed()<<",\"source_sat_validated\":"<<(source_sat_validated?"true":"false")
        <<",\"bound_metadata_used\":"<<(metadata_used?"true":"false")
        <<",\"selector_seed\":"<<seed<<",\"solver_seed\":"<<solver_seed
        <<",\"observation_scope\":"<<json(observation_scope)
        <<",\"observation_capacity\":"<<proof_options.certificate.max_observations
        <<",\"observation_coordinate_policy\":\"source_when_available_otherwise_native\""
        <<",\"certificate_backend\":"<<json(certificate_backend)
        <<",\"certificate_catalog\":"<<json(certificate_catalog)
        <<",\"certificate_reuse\":"<<(proof_options.reuse?"true":"false")
        <<(certificate_backend=="gram"?",\"source_gram_column_limit\":12288,\"source_gram_record_term_limit\":256":"")
        <<",\"certificate_input_verified\":"<<(certificate_input_verified?"true":"false")
        <<",\"loaded_library_path\":"<<json(loaded_library())
        <<",\"certificate_verified\":"<<(certificate_result.verified?"true":"false")
        <<",\"certificate_infeasible_region\":"<<(certificate_result.infeasible_region?"true":"false")
        <<",\"certificate_resource_exhausted\":"<<(certificate_result.resource_exhausted?"true":"false")
        <<",\"normalized_lower_bound\":"<<json(certificate_result.normalized_lower_bound)
        <<",\"integer_lower_bound\":"<<json(certificate_result.integer_lower_bound)
        <<",\"candidate_pool_fingerprint\":"<<json(certificate_result.candidate_pool_fingerprint)
        <<",\"pool_state\":"<<json(certificate_result.pool_state)
        <<",\"selected_templates_fingerprint\":"<<json(certificate_result.selected_templates_fingerprint)
        <<",\"pricing_trace_json\":"<<json(certificate_result.pricing_trace_json)
        <<",\"relaxation_observation_available\":"<<(relaxation_observation_available?"true":"false")
        <<",\"blocked_move_observations\":"<<blocked_move_observations
        <<",\"repair_state_observations\":"<<repair_state_observations
        <<",\"source_incumbent_observation_available\":"<<(source_incumbent_observation_available?"true":"false")
        <<",\"source_boundary_observations\":"<<source_boundary_observations
        <<",\"source_repair_observations\":"<<source_repair_observations
        <<",\"relaxation_answer\":"<<json(relaxation_answer)<<",\"relaxation_values\":{";
    bool first_relaxation_value=true;
    for(const auto& item:relaxation_values){
        if(!first_relaxation_value)out<<',';first_relaxation_value=false;out<<json(item.first)<<':'<<json(item.second);
    }
    out<<'}'
        <<",\"telemetry\":{\"nodes\":"<<stats.tree.nodes<<",\"leaves\":"<<stats.tree.leaves
        <<",\"closed\":"<<stats.tree.closed<<",\"splits\":"<<stats.tree.splits
        <<",\"closed_cache_hits\":"<<stats.tree.cache_hits
        <<",\"leaf_solver_checks\":"<<stats.tree.leaf_solver_checks
        <<",\"residual_propagation_closed\":"<<stats.tree.residual_propagation_closed
        <<",\"propagation_updates\":"<<stats.propagation_updates<<",\"propagation_lemmas\":"<<stats.propagation_lemmas
        <<",\"factor_lemmas\":"<<stats.factor_lemmas<<",\"factor_cancellations\":"<<stats.factor_cancellations
        <<",\"relaxation_calls\":"<<stats.relaxation_calls<<",\"relaxation_checks\":"<<stats.relaxation_checks
        <<",\"relaxation_closed\":"<<stats.relaxation_closed<<",\"refinements\":"<<stats.refinements
        <<",\"cuts\":"<<stats.cuts<<",\"integer_cuts\":"<<stats.integer_cuts
        <<",\"psd_cuts\":"<<stats.psd_cuts<<",\"source_candidates\":"<<stats.relaxation_source_candidates
        <<",\"certificate_checks\":"<<stats.certificate.coefficient_checks
        <<",\"quadratic_kernel_checks\":"<<stats.certificate.quadratic_kernel_checks
        <<",\"quadratic_kernel_hits\":"<<stats.certificate.quadratic_kernel_hits
        <<",\"quadratic_kernel_bypasses\":"<<stats.certificate.quadratic_kernel_bypasses
        <<",\"quadratic_kernel_entries_max\":"<<stats.certificate.quadratic_kernel_entries_max
        <<",\"quadratic_kernel_cells_max\":"<<stats.certificate.quadratic_kernel_cells_max
        <<",\"quadratic_kernel_bytes_max\":"<<stats.certificate.quadratic_kernel_bytes_max
        <<",\"certificate_unknown\":"<<stats.certificate.coefficient_unknown
        <<",\"certificate_candidates\":"<<stats.certificate.candidates
        <<",\"certificate_unique_premises\":"<<stats.certificate.unique_premises
        <<",\"certificate_objective_anchors\":"<<stats.certificate.objective_anchors
        <<",\"certificate_psd_forms\":"<<stats.certificate.psd_forms
        <<",\"certificate_planned_regions\":"<<stats.certificate.planned_regions
        <<",\"certificate_conflict_goals\":"<<stats.certificate.conflict_goals
        <<",\"certificate_verified_conflicts\":"<<stats.certificate.verified_conflicts
        <<",\"certificate_cover_attempts\":"<<stats.certificate.cover_attempts
        <<",\"certificate_master_variables_max\":"<<stats.certificate.restricted_master_variables_max
        <<",\"certificate_dual_checks\":"<<stats.certificate.dual_checks
        <<",\"certificate_dual_unknown\":"<<stats.certificate.dual_unknown
        <<",\"certificate_dual_verifications\":"<<stats.certificate.dual_verifications
        <<",\"certificate_dual_verification_failures\":"<<stats.certificate.dual_verification_failures
        <<",\"certificate_evaluation_separators\":"<<stats.certificate.evaluation_separators
        <<",\"certificate_partial_lift_separators\":"<<stats.certificate.partial_lift_separators
        <<",\"certificate_observations_complete\":"<<stats.certificate.observations_complete
        <<",\"certificate_observations_incomplete\":"<<stats.certificate.observations_incomplete
        <<",\"certificate_observations_partial\":"<<stats.certificate.observations_partial
        <<",\"certificate_observations_stale\":"<<stats.certificate.observations_stale
        <<",\"certificate_observations_derived\":"<<stats.certificate.observations_derived
        <<",\"certificate_priced_columns\":"<<stats.certificate.priced_columns
        <<",\"certificate_no_eligible_columns\":"<<stats.certificate.no_eligible_columns
        <<",\"certificate_active_capacity_stops\":"<<stats.certificate.active_capacity_stops
        <<",\"certificate_support_checks\":"<<stats.certificate.support_checks
        <<",\"certificate_support_unknown\":"<<stats.certificate.support_unknown
        <<",\"certificate_support_unsat\":"<<stats.certificate.support_unsat
        <<",\"certificate_support_replacements\":"<<stats.certificate.support_replacements
        <<",\"certificate_support_removed_columns\":"<<stats.certificate.support_removed_columns
        <<",\"certificate_support_capacity_increases\":"<<stats.certificate.support_capacity_increases
        <<",\"certificate_support_cuts\":"<<stats.certificate.support_cuts
        <<",\"certificate_seed_cuts\":"<<stats.certificate.seed_cuts
        <<",\"certificate_learned_cuts\":"<<stats.certificate.learned_cuts
        <<",\"certificate_duplicate_cuts\":"<<stats.certificate.duplicate_cuts
        <<",\"certificate_seed_zero_completed\":"<<stats.certificate.seed_zero_completed
        <<",\"certificate_cut_size_max\":"<<stats.certificate.cut_size_max
        <<",\"certificate_boundary_available\":"<<stats.certificate.boundary_available
        <<",\"certificate_repair_available\":"<<stats.certificate.repair_available
        <<",\"certificate_boundary_eligible\":"<<stats.certificate.boundary_eligible
        <<",\"certificate_repair_eligible\":"<<stats.certificate.repair_eligible
        <<",\"certificate_boundary_selected\":"<<stats.certificate.boundary_selected
        <<",\"certificate_repair_selected\":"<<stats.certificate.repair_selected
        <<",\"certificate_boundary_used\":"<<stats.certificate.boundary_used
        <<",\"certificate_repair_used\":"<<stats.certificate.repair_used
        <<",\"certificate_observation_scope_filtered\":"<<stats.certificate.observation_scope_filtered
        <<",\"certificate_observation_capacity_dropped\":"<<stats.certificate.observation_capacity_dropped
        <<",\"certificate_source_observations_available\":"<<stats.certificate.source_observations_available
        <<",\"certificate_source_observations_unavailable\":"<<stats.certificate.source_observations_unavailable
        <<",\"certificate_source_observations_resource_exhausted\":"<<stats.certificate.source_observations_resource_exhausted
        <<",\"certificate_source_observations_incomplete\":"<<stats.certificate.source_observations_incomplete
        <<",\"certificate_source_observations_eligible\":"<<stats.certificate.source_observations_eligible
        <<",\"certificate_source_observations_selected\":"<<stats.certificate.source_observations_selected
        <<",\"certificate_source_observations_used\":"<<stats.certificate.source_observations_used
        <<",\"certificate_native_observations_eligible\":"<<stats.certificate.native_observations_eligible
        <<",\"certificate_native_observations_selected\":"<<stats.certificate.native_observations_selected
        <<",\"certificate_native_observations_used\":"<<stats.certificate.native_observations_used
        <<",\"certificate_column_master_calls\":"<<stats.certificate.column_master_calls
        <<",\"certificate_column_pricing_calls\":"<<stats.certificate.column_pricing_calls
        <<",\"certificate_column_added\":"<<stats.certificate.column_added
        <<",\"certificate_column_seed_sets\":"<<stats.certificate.column_seed_sets
        <<",\"certificate_column_seed_duplicates\":"<<stats.certificate.column_seed_duplicates
        <<",\"certificate_column_obstructions\":"<<stats.certificate.column_obstructions
        <<",\"certificate_weighted_product_candidates_max\":"<<stats.certificate.weighted_product_candidates_max
        <<",\"certificate_product_discovery_scans_max\":"<<stats.certificate.product_discovery_scans_max
        <<",\"certificate_product_discovery_limit_reached\":"<<stats.certificate.product_discovery_limit_reached
        <<",\"certificate_quotient_builds\":"<<stats.certificate.quotient_builds
        <<",\"certificate_quotient_cache_hits\":"<<stats.certificate.quotient_cache_hits
        <<",\"certificate_quotient_build_microseconds\":"<<stats.certificate.quotient_build_microseconds
        <<",\"certificate_quotient_rows_max\":"<<stats.certificate.quotient_rows_max
        <<",\"certificate_quotient_rank_max\":"<<stats.certificate.quotient_rank_max
        <<",\"certificate_quotient_equalities_max\":"<<stats.certificate.quotient_equalities_max
        <<",\"certificate_quotient_cells_max\":"<<stats.certificate.quotient_cells_max
        <<",\"certificate_quotient_seed_covered\":"<<stats.certificate.quotient_seed_covered
        <<",\"certificate_quotient_factor_builds\":"<<stats.certificate.quotient_factor_builds
        <<",\"certificate_quotient_project_calls\":"<<stats.certificate.quotient_project_calls
        <<",\"certificate_quotient_project_hits\":"<<stats.certificate.quotient_project_hits
        <<",\"certificate_quotient_project_bypasses\":"<<stats.certificate.quotient_project_bypasses
        <<",\"certificate_quotient_project_microseconds\":"<<stats.certificate.quotient_project_microseconds
        <<",\"certificate_quotient_cache_saturations\":"<<stats.certificate.quotient_cache_saturations
        <<",\"certificate_quotient_frame_failures\":"<<stats.certificate.quotient_frame_failures
        <<",\"certificate_quotient_factor_failures\":"<<stats.certificate.quotient_factor_failures
        <<",\"certificate_quotient_projection_failures\":"<<stats.certificate.quotient_projection_failures
        <<",\"certificate_quotient_recovery_failures\":"<<stats.certificate.quotient_recovery_failures
        <<",\"certificate_quotient_lift_failures\":"<<stats.certificate.quotient_lift_failures
        <<",\"certificate_quotient_bytes_max\":"<<stats.certificate.quotient_bytes_max
        <<",\"certificate_quotient_cached_columns_max\":"<<stats.certificate.quotient_cached_columns_max
        <<",\"certificate_quotient_projected_cells_max\":"<<stats.certificate.quotient_projected_cells_max
        <<",\"certificate_quotient_projected_bytes_max\":"<<stats.certificate.quotient_projected_bytes_max
        <<",\"certificate_selected\":"<<stats.certificate.selected_templates
        <<",\"certificate_used\":"<<stats.certificate.used_templates
        <<",\"certificate_expansions\":"<<stats.certificate.column_expansions
        <<",\"certificate_core_columns\":"<<stats.certificate.core_columns
        <<",\"certificate_blocked_moves\":"<<stats.certificate.blocked_moves
        <<",\"certificate_joint_violations\":"<<stats.certificate.joint_violations
        <<",\"certificate_closed\":"<<stats.certificate_closed<<"}}";
    if(telemetry_allowed){
        std::ofstream file(telemetry_path);if(!file||!(file<<out.str()<<'\n'))code=2;
    }
    std::cout<<out.str()<<std::endl;return code;
}
// The independently linked frontend supports saved-query replay without
// executing a second, untracked binary outside its frozen runtime.
int run_plain_query_cli(int argc,char* argv[]) {
    try {
        if(argc==2&&(std::string(argv[1])=="--version"||std::string(argv[1])=="-version")){
            std::cout<<"Z3 version "<<Z3_get_full_version()<<std::endl;return 0;
        }
        if(argc!=2||std::string(argv[1])=="--help"||std::string(argv[1])=="-h"){
            char mode[]="--nia-ls",help[]="--help";char* args[]={argv[0],mode,help};
            return run_frontend(3,args);
        }
        z3::context context;z3::solver solver(context);solver.from_file(argv[1]);
        std::cout<<solver.check()<<std::endl;return 0;
    }catch(const z3::exception& error){std::cerr<<error.msg()<<std::endl;return 2;}
    catch(const std::exception& error){std::cerr<<error.what()<<std::endl;return 2;}
}
}}
