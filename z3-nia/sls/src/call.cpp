//
//  call.cpp
//  lia_ls
//
//  Created by DouglasLee on 2021/11/2.
//

#include "call.h"
#ifdef NIA_LS_EMBEDDED
#include "nia_frontend.h"
#endif
#include "nia_linear_initialize.h"
#include "nia_lia_sls.h"
#include "nia_omt_first.h"
#include "nia_omt_optimize.h"
#include "nia_omt_input.h"
#include <cmath>
#include<map>
#include<limits>
#include <set>
#include <iomanip>
#include <sstream>
using namespace std;
std::map<std::string, int64_t> restored_md;
namespace {
thread_local double embedded_import_seconds=0;
#ifdef NIA_LS_EMBEDDED
thread_local const std::function<void()>* embedded_before_input=nullptr;
#endif
}
namespace call{
Call_fun::Call_fun(){
    m_ls=new nia::ls_solver(0,INT64_MAX,true);
}

int Call_fun::func(int argc,char *argv[]){
    const auto invocation_began=std::chrono::steady_clock::now()-
        std::chrono::duration_cast<std::chrono::steady_clock::duration>(std::chrono::duration<double>(embedded_import_seconds));
    unsigned z3_major,z3_minor,z3_build,z3_revision;
    Z3_get_version(&z3_major,&z3_minor,&z3_build,&z3_revision);
    if(z3_major!=5||z3_minor!=1||z3_build!=0){
        std::cerr<<"NIA_LS requires Z3 5.1.0; loaded "<<Z3_get_full_version()<<'\n';
        delete m_ls;
        return 2;
    }
    if(argc==2&&std::string(argv[1])=="--z3-version"){
        std::cout<<Z3_get_full_version()<<'\n';
        delete m_ls;
        return 0;
    }
    const bool help=argc==2 && std::string(argv[1])=="--help";
    if(argc<2 || help){
        (help?std::cout:std::cerr)
            <<"usage: nia_ls --z3-version | nia_ls <input> [--initialize=on|off] "
              "[--restart-repair=on|off] [--equality-protection=on|off] [--seed=N] [--model-output=path] [--import-only|--first-solution|--optimize] [--target=integer] [--large-target=positive-integer] [--prove-unbounded] [--unbounded-threshold=positive-integer] [--prove-optimal] [--optimality-resume] [--optimality-burst] [--optimality-cutset] [--optimality-balanced] [--optimality-stall=seconds] [--optimality-timeout=seconds] [--optimality-search-window=seconds] [--initial-z3-after=seconds] [--initial-z3-timeout=seconds] [--optimality-query-output=path] [--isolate-exchange-context] [--slack-repair] [--smt-exchange=backend] [--timeout=seconds]\n";
        (help?std::cout:std::cerr)
            <<"--plain-z3-proof checks the complete strict improvement query with default Z3 only; conflicts with auxiliary proof options.\n"
            <<"--independent-optimize runs standard Z3 Optimize without a local-search bound; requires --optimality-resume and --prove-optimal.\n"
            <<"--seed-optimize-bound seeds standard Optimize with the verified value at its first proof window; requires --independent-optimize.\n"
            <<"--smt-improvement uses strict source queries after the first feasible model; requires --prove-optimal.\n"
            <<"--strict-bound-sls uses ordinary feasibility SLS on a strict objective constraint after the first model.\n"
            <<"--no-objective-sls keeps feasibility search and scheduled proofs; requires --prove-optimal.\n";
        (help?std::cout:std::cerr)
            <<"--objective-activity=initial|all seeds Z3 activity from paired local objective probes.\n";
        (help?std::cout:std::cerr)
            <<"--conditional-objective-bound learns source-scoped bounds to guide local improvement; requires --prove-optimal.\n";
        (help?std::cout:std::cerr)
            <<"--source-projection-proof tries source product constraints to refute strict improvement; requires --prove-optimal.\n"
            <<"--integer-budget-proof bounds products over fixed integer budgets; requires --prove-optimal.\n"
            <<"--quadratic-ellipsoid searches strict improvements of a positive definite oriented objective; requires --prove-optimal.\n"
            <<"--symbolic-cover-proof checks an integer projection with exact finite product links; requires --prove-optimal.\n"
            <<"--product-threshold-proof checks exact product thresholds in integer difference logic; requires --prove-optimal.\n"
            <<"--product-threshold-witness returns validated improving models from difference logic; requires --product-threshold-proof.\n";
        (help?std::cout:std::cerr)
            <<"--objective-slice checks and refines an original-source assertion subset; requires --prove-optimal.\n"
            <<"--sls-guided-slice prioritizes constraints that obstruct improving local moves; requires --objective-slice.\n";
        (help?std::cout:std::cerr)
            <<"--objective-slice-budget=SECONDS sets its finite allowance (default 2); requires --objective-slice.\n";
        (help?std::cout:std::cerr)
            <<"--optimality-tail caps a balanced wait near the total deadline; requires --optimality-balanced and --prove-optimal.\n"
            <<"--optimality-proof-budget=seconds caps cumulative time in dedicated finite proof checks.\n";
        (help?std::cout:std::cerr)
            <<"--advisory-share=FRACTION shares a finite auxiliary prefix of the first proof window (0<FRACTION<1); requires --prove-optimal.\n";
        (help?std::cout:std::cerr)
            <<"--optimality-bv-seconds=SECONDS tries native BV for a soft wall budget before default (0 OFF, or [0.001,1200]); requires --prove-optimal.\n";
        (help?std::cout:std::cerr)
            <<"--guarded-product enables a source-bound QF_LRA proof phase with guarded cubic consequences (OFF by default, at most 3 wall seconds); requires --prove-optimal.\n";
        (help?std::cout:std::cerr)
            <<"--trajectory-ray checks incumbent improvement directions for unboundedness; requires --prove-unbounded.\n"
            <<"--step-domain-ray checks integer half lines through verified incumbents; requires --prove-unbounded.\n"
            <<"--stalled-axis-ray checks integer half lines when improvement stalls. Requires both proof modes.\n"
            <<"--trajectory-only-ray skips threshold-triggered direction search; requires --trajectory-ray.\n"
            <<"--mixed-trajectory-ray combines two verified improving moves into one checked ray; requires --trajectory-ray.\n"
            <<"--axis-projection synthesizes a ray along a single linear objective before feasibility; requires --prove-unbounded.\n"
            <<"--projected-trajectory-ray keeps displacement on objective variables; requires --trajectory-ray.\n"
            <<"--mask-trajectory-ray searches coordinate subsets by failing clauses; requires --trajectory-ray.\n"
            <<"--projected-trajectory-only skips raw directions; requires a projection mode.\n"
            <<"--restore-trajectory-ray also restores displacements from failed tail clauses.\n"
            <<"--polynomial-trajectory-ray checks lifted integer trajectories; requires --trajectory-ray.\n"
            <<"--coordinate-core omits legacy geometric extrapolation, strict-bound repair and guarded kicks.\n"
            <<"--direct-coordinate-repair uses unprojected primitive moves after feasibility; requires --coordinate-core.\n"
            <<"--affine-face-search proposes joint integer moves on affine equality faces.\n"
            <<"--step-domain-search proposes exact integer jumps over feasible clause intervals.\n"
            <<"--polynomial-arc-search proposes joint integer moves along quadratic definitions.\n"
            <<"--guarded-step-jumps jointly changes a Boolean guard and an integer step; requires --step-domain-search.\n"
            <<"--objective-neighborhood-repair repairs an improving move in a growing residual neighborhood.\n"
            <<"--adaptive-goal-score learns hard-constraint and target-gap scales.\n"
            <<"--incumbent-search=direct|affine|sparse tries native improvement before a source proof.\n"
            <<"--goal-escape-memory penalizes recent failed repair entries for the same incumbent.\n"
            <<"--goal-initialization builds initial candidates from objective-related constraints.\n"
            <<"--repair-goal-seed repairs those candidates while retaining their objective level.\n"
            <<"--operator-schedule=round-robin|ucb selects an available local operator on each trial.\n"
            <<"--objective-frontier uses source proofs to refine exploratory objective thresholds.\n"
            <<"--certified-gap-proof proves a source bound and checks the remaining integer objective interval.\n";
        delete m_ls;
        return help?0:2;
    }
    bool initialize_enabled=true;
    bool import_only=false;
    bool first_solution=false;
    bool optimize=false;
    std::string optimization_target;
    std::string large_target;
    bool prove_unbounded=false,unbounded_threshold_given=false;
    nia::OmtTrajectoryOptions trajectory;
    std::string unbounded_threshold="1000000";
    nia::OmtOptimalityOptions optimality;
    bool optimality_options_given=false;
    bool auxiliary_parameter_given=false;
    bool slice_budget_given=false;
    double timeout_seconds=1200.0;
    m_ls->restart_repair_enabled=true;
    m_ls->equality_protection=true;
    std::string model_output;
    for(int arg=2;arg<argc;++arg){
        const std::string option=argv[arg];
        if(option=="--import-only")import_only=true;
        else if(option=="--first-solution")first_solution=true;
        else if(option=="--optimize")optimize=true;
        else if(option=="--prove-unbounded")prove_unbounded=true;
        else if(option=="--trajectory-ray")trajectory.enabled=true;
        else if(option=="--step-domain-ray")trajectory.step_domain=true;
        else if(option=="--stalled-axis-ray")trajectory.stalled_axis=true;
        else if(option=="--trajectory-only-ray")trajectory.skip_direction_search=true;
        else if(option=="--mixed-trajectory-ray")trajectory.mixed=true;
        else if(option=="--axis-projection")optimality.axis_projection=true;
        else if(option=="--projected-trajectory-ray")trajectory.projected=true;
        else if(option=="--mask-trajectory-ray")trajectory.mask=true;
        else if(option=="--projected-trajectory-only")trajectory.projection_only=true;
        else if(option=="--restore-trajectory-ray")trajectory.projected=trajectory.restore_projection=true;
        else if(option=="--polynomial-trajectory-ray")trajectory.polynomial=true;
        else if(option=="--prove-optimal")optimality.enabled=true;
        else if(option=="--plain-z3-proof")optimality.plain_z3_proof=true;
        else if(option=="--independent-optimize")optimality.independent_optimize=true;
        else if(option=="--seed-optimize-bound")optimality.seed_optimize_bound=true;
        else if(option=="--smt-improvement")optimality.smt_improvement=true;
        else if(option=="--strict-bound-sls")optimality.strict_bound_sls=true;
        else if(option=="--no-objective-sls")optimality.no_objective_sls=true;
        else if(option.rfind("--incumbent-search=",0)==0){
            const auto method=option.substr(option.find('=')+1);
            if(method=="direct")optimality.incumbent_search=nia::OmtIncumbentSearch::direct;
            else if(method=="affine")optimality.incumbent_search=nia::OmtIncumbentSearch::affine;
            else if(method=="sparse")optimality.incumbent_search=nia::OmtIncumbentSearch::sparse;
            else {std::cerr<<"--incumbent-search requires direct, affine, or sparse\n";delete m_ls;return 2;}
        }
        else if(option=="--conditional-objective-bound")optimality.conditional_objective_bound=true;
        else if(option=="--source-projection-proof")optimality.source_projection_proof=true;
        else if(option=="--integer-budget-proof")optimality.integer_budget_proof=true;
        else if(option=="--quadratic-ellipsoid")optimality.quadratic_ellipsoid=true;
        else if(option=="--symbolic-cover-proof")optimality.symbolic_cover_proof=true;
        else if(option=="--product-threshold-proof")optimality.product_threshold_proof=true;
        else if(option=="--product-threshold-witness")optimality.product_threshold_witness=true;
        else if(option=="--coordinate-core")optimality.coordinate_core=true;
        else if(option=="--direct-coordinate-repair")optimality.direct_coordinate_repair=true;
        else if(option=="--affine-face-search")optimality.affine_face_search=true;
        else if(option=="--step-domain-search")optimality.step_domain_search=true;
        else if(option=="--polynomial-arc-search")optimality.polynomial_arc_search=true;
        else if(option=="--guarded-step-jumps")optimality.guarded_step_jumps=true;
        else if(option=="--objective-neighborhood-repair")optimality.objective_neighborhood_repair=true;
        else if(option=="--adaptive-goal-score")optimality.adaptive_goal_score=true;
        else if(option=="--goal-escape-memory")optimality.goal_escape_memory=true;
        else if(option=="--goal-initialization")optimality.goal_initialization=true;
        else if(option=="--repair-goal-seed")optimality.repair_goal_seed=true;
        else if(option=="--objective-frontier")optimality.objective_frontier=true;
        else if(option=="--certified-gap-proof"){
            optimality.objective_frontier=true;
            optimality.certified_gap_proof=true;
        }
        else if(option.rfind("--operator-schedule=",0)==0){
            const auto value=option.substr(option.find('=')+1);
            if(value=="round-robin")optimality.operator_schedule=nia::OmtOperatorSchedule::round_robin;
            else if(value=="ucb")optimality.operator_schedule=nia::OmtOperatorSchedule::windowed_ucb;
            else {std::cerr<<"--operator-schedule requires round-robin or ucb\n";delete m_ls;return 2;}
        }
        else if(option=="--optimality-resume"){optimality.resume=true;optimality_options_given=true;}
        else if(option=="--optimality-burst"){optimality.burst=true;optimality_options_given=true;}
        else if(option=="--optimality-cutset"){optimality.cutset=true;optimality_options_given=true;}
        else if(option=="--optimality-balanced"){optimality.balanced=true;optimality_options_given=true;}
        else if(option=="--optimality-tail")optimality.tail=true;
        else if(option=="--guarded-product")optimality.guarded_product=true;
        else if(option=="--residue-bound-proof")optimality.residue_bound_proof=true;
        else if(option.rfind("--optimality-bv-seconds=",0)==0){
            auxiliary_parameter_given=true;
            try{
                const std::string value=option.substr(option.find('=')+1);
                size_t used=0;const double seconds=std::stod(value,&used);
                if(value.find_first_not_of("+-0123456789.eE")!=std::string::npos||used!=value.size()
                   ||!std::isfinite(seconds)||seconds<0||seconds>1200||(seconds>0&&seconds<.001))
                    throw std::invalid_argument("seconds");
                optimality.bv_seconds=seconds;
                if(seconds>0)optimality_options_given=true;
            }catch(...){std::cerr<<"invalid BV seconds: expected 0 (OFF) or finite seconds in [0.001,1200]\n";delete m_ls;return 2;}
        }
        else if(option.rfind("--advisory-share=",0)==0){
            auxiliary_parameter_given=true;
            try{
                const std::string value=option.substr(option.find('=')+1);
                size_t used=0;const double share=std::stod(value,&used);
                if(value.find_first_of(" \t\r\n")!=std::string::npos||used!=value.size()
                   ||!std::isfinite(share)||share<=0||share>=1)throw std::invalid_argument("fraction");
                optimality.advisory_share=share;
            }catch(...){std::cerr<<"invalid advisory fraction: expected a finite fraction strictly between 0 and 1\n";delete m_ls;return 2;}
        }
        else if(option=="--objective-slice")optimality.objective_slice=true;
        else if(option=="--sls-guided-slice")optimality.sls_guided_slice=true;
        else if(option=="--objective-activity=initial"||option=="--objective-activity=all"){
#ifdef NIA_LS_EMBEDDED
            optimality.objective_activity=option=="--objective-activity=all"
                ?nia::OmtObjectiveActivity::all:nia::OmtObjectiveActivity::initial;
#else
            std::cerr<<"--objective-activity requires embedded Z3\n";delete m_ls;return 2;
#endif
        }
        else if(option.rfind("--objective-slice-budget=",0)==0){
            slice_budget_given=true;
            try{
                const std::string value=option.substr(option.find('=')+1);
                size_t used=0;const double seconds=std::stod(value,&used);
                if(value.find_first_of(" \t\r\n")!=std::string::npos||used!=value.size()
                   ||!std::isfinite(seconds)||seconds<=0)throw std::invalid_argument("seconds");
                optimality.objective_slice_budget_seconds=seconds;
            }catch(...){std::cerr<<"invalid objective-slice budget: expected finite positive seconds\n";delete m_ls;return 2;}
        }
        else if(option=="--isolate-exchange-context")optimality.isolate_exchange_context=true;
        else if(option=="--slack-repair")optimality.slack_repair=true;
        else if(option.rfind("--smt-exchange=",0)==0){
            const auto mode=option.substr(std::string("--smt-exchange=").size());
            if(mode=="backend")optimality.smt_exchange=1;
            else {std::cerr<<"invalid --smt-exchange: expected backend\n";delete m_ls;return 2;}
        }
        else if(option.rfind("--optimality-stall=",0)==0 || option.rfind("--optimality-timeout=",0)==0
            ||option.rfind("--optimality-proof-budget=",0)==0){
            optimality_options_given=true;
            try{
                const std::string value=option.substr(option.find('=')+1);
                size_t used=0;const double seconds=std::stod(value,&used);
                if(used!=value.size()||!std::isfinite(seconds)||seconds<=0)throw std::invalid_argument("seconds");
                if(option.rfind("--optimality-stall=",0)==0)optimality.stall_seconds=seconds;
                else if(option.rfind("--optimality-proof-budget=",0)==0)optimality.proof_budget_seconds=seconds;
                else optimality.timeout_seconds=seconds;
            }catch(...){std::cerr<<"invalid optimality seconds: expected a finite positive number\n";delete m_ls;return 2;}
        }
        else if(option.rfind("--optimality-search-window=",0)==0){
            try{
                const std::string value=option.substr(option.find('=')+1);
                size_t used=0;const double seconds=std::stod(value,&used);
                if(used!=value.size()||!std::isfinite(seconds)||seconds<0)throw std::invalid_argument("seconds");
                optimality.search_window_seconds=seconds;
                if(seconds>0)optimality_options_given=true;
            }catch(...){std::cerr<<"invalid optimality search window: expected a finite nonnegative number\n";delete m_ls;return 2;}
        }
        else if(option.rfind("--initial-z3-after=",0)==0 || option.rfind("--initial-z3-timeout=",0)==0){
            try{
                const bool after=option.rfind("--initial-z3-after=",0)==0;
                const std::string value=option.substr(option.find('=')+1);
                size_t used=0;const double seconds=std::stod(value,&used);
                if(used!=value.size()||!std::isfinite(seconds)||(after?seconds<0:seconds<=0))
                    throw std::invalid_argument("seconds");
                if(after)optimality.initial_z3_after_seconds=seconds;
                else optimality.initial_z3_timeout_seconds=seconds;
            }catch(...){std::cerr<<"invalid initial Z3 timing: after must be finite and nonnegative; timeout must be finite and positive\n";delete m_ls;return 2;}
        }
        else if(option.rfind("--optimality-query-output=",0)==0){
            optimality_options_given=true;
            optimality.query_output=option.substr(std::string("--optimality-query-output=").size());
            if(optimality.query_output.empty()){std::cerr<<"empty optimality query output path\n";delete m_ls;return 2;}
        }
        else if(option.rfind("--unbounded-threshold=",0)==0){
            unbounded_threshold=option.substr(std::string("--unbounded-threshold=").size());
            unbounded_threshold_given=true;
            __int128_t magnitude;
            if(unbounded_threshold.empty()||unbounded_threshold.find_first_not_of("0123456789")!=std::string::npos
               ||!nia::parse_omt_integer(unbounded_threshold,magnitude)||magnitude<=0){
                std::cerr<<"invalid unbounded threshold: expected a positive integer at most 2^127-1\n";
                delete m_ls;return 2;
            }
        }
        else if(option.rfind("--target=",0)==0){
            optimization_target=option.substr(9);
            size_t begin=(!optimization_target.empty() && optimization_target[0]=='-')?1:0;
            if(begin==optimization_target.size() || !std::all_of(optimization_target.begin()+begin,optimization_target.end(),[](char c){return c>='0'&&c<='9';})){
                std::cerr<<"invalid optimization target\n";delete m_ls;return 2;
            }
        }
        else if(option.rfind("--large-target=",0)==0){
            large_target=option.substr(15);
            __int128_t magnitude;
            if(large_target.empty()||large_target.find_first_not_of("0123456789")!=std::string::npos
               ||!nia::parse_omt_integer(large_target,magnitude)||magnitude<=0){
                std::cerr<<"invalid finite large target: expected a positive integer at most 2^127-1\n";
                delete m_ls;return 2;
            }
        }
        else if(option.rfind("--timeout=",0)==0){
            try{
                const std::string value=option.substr(10);
                size_t used=0;timeout_seconds=std::stod(value,&used);
                if(used!=value.size() || !std::isfinite(timeout_seconds) || timeout_seconds<=0)
                    throw std::invalid_argument("timeout");
            }catch(...){std::cerr<<"invalid timeout\n";delete m_ls;return 2;}
        }
        else if(option=="--initialize=on")initialize_enabled=true;
        else if(option=="--initialize=off")initialize_enabled=false;
        else if(option=="--restart-repair=on")m_ls->restart_repair_enabled=true;
        else if(option=="--restart-repair=off")m_ls->restart_repair_enabled=false;
        else if(option=="--equality-protection=on")m_ls->equality_protection=true;
        else if(option=="--equality-protection=off")m_ls->equality_protection=false;
        else if(option.rfind("--seed=",0)==0){
            try{
                const std::string value=option.substr(7);
                if(value.empty() || !std::all_of(value.begin(),value.end(),[](char ch){return ch>='0' && ch<='9';}))
                    throw std::invalid_argument("seed");
                unsigned long seed=std::stoul(value);
                if(seed>std::numeric_limits<unsigned>::max())throw std::out_of_range("seed");
                nia::lia_seed=static_cast<unsigned>(seed);m_ls->mt.seed(nia::lia_seed);
            }catch(...){std::cerr<<"invalid seed\n";delete m_ls;return 2;}
        }
        else if(option.rfind("--model-output=",0)==0 && option.size()>15)model_output=option.substr(15);
        else{
            std::cerr<<"unknown option: "<<option<<"\n";
            delete m_ls;
            return 2;
        }
    }
    if(int(import_only)+int(first_solution)+int(optimize)>1 || ((!optimization_target.empty()||!large_target.empty())&&!optimize)){
        std::cerr<<"execution modes are mutually exclusive; --target and --large-target require --optimize\n";
        delete m_ls;return 2;
    }
    if((prove_unbounded&&!optimize)||(unbounded_threshold_given&&!prove_unbounded)){
        std::cerr<<"--prove-unbounded requires --optimize; --unbounded-threshold requires --prove-unbounded\n";
        delete m_ls;return 2;
    }
    if(trajectory.enabled&&!prove_unbounded){
        std::cerr<<"--trajectory-ray requires --prove-unbounded\n";delete m_ls;return 2;
    }
    if(trajectory.step_domain&&!prove_unbounded){
        std::cerr<<"--step-domain-ray requires --prove-unbounded\n";delete m_ls;return 2;
    }
    if(trajectory.stalled_axis&&(!prove_unbounded||!optimality.enabled)){
        std::cerr<<"--stalled-axis-ray requires --prove-unbounded and --prove-optimal\n";delete m_ls;return 2;
    }
    if(optimality.axis_projection&&!prove_unbounded){
        std::cerr<<"--axis-projection requires --prove-unbounded\n";delete m_ls;return 2;
    }
    if(trajectory.mask&&(!trajectory.enabled||trajectory.polynomial||trajectory.mixed||trajectory.projected)){
        std::cerr<<"--mask-trajectory-ray requires --trajectory-ray and excludes other trajectory methods\n";
        delete m_ls;return 2;
    }
    if(trajectory.projected&&!trajectory.enabled){
        std::cerr<<"projected trajectory options require --trajectory-ray\n";delete m_ls;return 2;
    }
    if(trajectory.projection_only&&(!trajectory.projected||trajectory.mixed||trajectory.polynomial)){
        std::cerr<<"--projected-trajectory-only requires projection and excludes mixed and polynomial modes\n";delete m_ls;return 2;
    }
    if(trajectory.polynomial&&!trajectory.enabled){
        std::cerr<<"--polynomial-trajectory-ray requires --trajectory-ray\n";delete m_ls;return 2;
    }
    if(trajectory.mixed&&!trajectory.enabled){
        std::cerr<<"--mixed-trajectory-ray requires --trajectory-ray\n";delete m_ls;return 2;
    }
    if(trajectory.skip_direction_search&&(!trajectory.enabled||optimality.axis_projection)){
        std::cerr<<"--trajectory-only-ray requires --trajectory-ray and excludes --axis-projection\n";delete m_ls;return 2;
    }
    if(optimality.smt_improvement&&!optimality.enabled){
        std::cerr<<"--smt-improvement requires --prove-optimal\n";delete m_ls;return 2;
    }
    if(optimality.no_objective_sls&&(!optimize||!optimality.enabled)){
        std::cerr<<"--no-objective-sls requires --optimize and --prove-optimal\n";
        delete m_ls;return 2;
    }
    if(optimality.no_objective_sls&&(optimality.smt_improvement||optimality.strict_bound_sls)){
        std::cerr<<"--no-objective-sls conflicts with --smt-improvement and --strict-bound-sls\n";
        delete m_ls;return 2;
    }
    if(optimality.incumbent_search!=nia::OmtIncumbentSearch::disabled&&!optimality.enabled){
        std::cerr<<"--incumbent-search requires --prove-optimal\n";delete m_ls;return 2;
    }
    if(optimality.guarded_step_jumps&&!optimality.step_domain_search){
        std::cerr<<"--guarded-step-jumps requires --step-domain-search\n";delete m_ls;return 2;
    }
    if(optimality.goal_escape_memory&&!optimality.adaptive_goal_score){
        std::cerr<<"--goal-escape-memory requires --adaptive-goal-score\n";delete m_ls;return 2;
    }
    if(optimality.repair_goal_seed&&!optimality.goal_initialization){
        std::cerr<<"--repair-goal-seed requires --goal-initialization\n";delete m_ls;return 2;
    }
    if(optimality.direct_coordinate_repair&&!optimality.coordinate_core){
        std::cerr<<"--direct-coordinate-repair requires --coordinate-core\n";delete m_ls;return 2;
    }
    if(optimality.smt_improvement&&(optimality.affine_face_search||optimality.step_domain_search||optimality.polynomial_arc_search||optimality.objective_neighborhood_repair
        ||optimality.adaptive_goal_score||optimality.operator_schedule!=nia::OmtOperatorSchedule::fixed)){
        std::cerr<<"--smt-improvement conflicts with local objective move and scoring options\n";delete m_ls;return 2;
    }
    if(optimality.strict_bound_sls&&(!optimize||optimality.smt_improvement||optimality.coordinate_core
        ||optimality.affine_face_search||optimality.step_domain_search||optimality.polynomial_arc_search
        ||optimality.slack_repair||optimality.objective_neighborhood_repair||optimality.adaptive_goal_score
        ||optimality.operator_schedule!=nia::OmtOperatorSchedule::fixed
        ||optimality.incumbent_search!=nia::OmtIncumbentSearch::disabled)){
        std::cerr<<"--strict-bound-sls conflicts with other objective search options or a non-optimization mode\n";
        delete m_ls;return 2;
    }
    if(optimality.conditional_objective_bound&&(!optimality.enabled||optimality.plain_z3_proof
        ||optimality.independent_optimize||optimality.smt_improvement)){
        std::cerr<<"--conditional-objective-bound requires --prove-optimal with local objective search and coupled proofs\n";
        delete m_ls;return 2;
    }
    if(optimality.source_projection_proof&&!optimality.enabled){
        std::cerr<<"--source-projection-proof requires --prove-optimal\n";delete m_ls;return 2;
    }
    if(optimality.integer_budget_proof&&!optimality.enabled){
        std::cerr<<"--integer-budget-proof requires --prove-optimal\n";delete m_ls;return 2;
    }
    if(optimality.quadratic_ellipsoid&&!optimality.enabled){
        std::cerr<<"--quadratic-ellipsoid requires --prove-optimal\n";delete m_ls;return 2;
    }
    if(optimality.symbolic_cover_proof&&!optimality.enabled){
        std::cerr<<"--symbolic-cover-proof requires --prove-optimal\n";delete m_ls;return 2;
    }
    if(optimality.product_threshold_proof&&!optimality.enabled){
        std::cerr<<"--product-threshold-proof requires --prove-optimal\n";delete m_ls;return 2;
    }
    if(optimality.product_threshold_witness&&!optimality.product_threshold_proof){
        std::cerr<<"--product-threshold-witness requires --product-threshold-proof\n";delete m_ls;return 2;
    }
    if(optimality.plain_z3_proof&&!optimality.enabled){
        std::cerr<<"--plain-z3-proof requires --prove-optimal\n";
        delete m_ls;return 2;
    }
    if(optimality.plain_z3_proof&&(auxiliary_parameter_given||slice_budget_given
        ||optimality.cutset||optimality.smt_exchange
        ||optimality.isolate_exchange_context||optimality.objective_slice||optimality.guarded_product
        ||optimality.residue_bound_proof||optimality.source_projection_proof||optimality.integer_budget_proof
        ||optimality.quadratic_ellipsoid||optimality.symbolic_cover_proof||optimality.product_threshold_proof
        ||optimality.objective_activity!=nia::OmtObjectiveActivity::off)){
        std::cerr<<"--plain-z3-proof conflicts with auxiliary proof options\n";
        delete m_ls;return 2;
    }
    if(optimality.independent_optimize&&(!optimality.enabled||!optimality.resume
        ||optimality.plain_z3_proof||optimality.objective_frontier||optimality.smt_improvement
        ||optimality.quadratic_ellipsoid||optimality.symbolic_cover_proof||optimality.product_threshold_proof)){
        std::cerr<<"--independent-optimize requires --prove-optimal and --optimality-resume, and selects its own proof backend\n";
        delete m_ls;return 2;
    }
    if(optimality.seed_optimize_bound&&!optimality.independent_optimize){
        std::cerr<<"--seed-optimize-bound requires --independent-optimize\n";delete m_ls;return 2;
    }
    if(optimality.tail&&(!optimality.balanced||!optimality.enabled)){
        std::cerr<<"--optimality-tail requires --optimality-balanced and --prove-optimal\n";
        delete m_ls;return 2;
    }
    if(optimality.residue_bound_proof&&!optimality.enabled){
        std::cerr<<"--residue-bound-proof requires --prove-optimal\n";delete m_ls;return 2;
    }
    if(optimality.objective_frontier&&!optimality.enabled){
        std::cerr<<"--objective-frontier requires --prove-optimal\n";delete m_ls;return 2;
    }
    if(optimality.advisory_share>0&&!optimality.enabled){
        std::cerr<<"--advisory-share requires --prove-optimal\n";delete m_ls;return 2;
    }
    if(optimality.guarded_product&&!optimality.enabled){
        std::cerr<<"--guarded-product requires --prove-optimal\n";delete m_ls;return 2;
    }
    if((optimality.enabled&&!optimize)||((optimality_options_given
        ||optimality.initial_z3_after_seconds!=0||optimality.initial_z3_timeout_seconds!=120)&&!optimality.enabled)){
        std::cerr<<"--prove-optimal requires --optimize; --optimality-* and nondefault --initial-z3-* require --prove-optimal\n";
        delete m_ls;return 2;
    }
    if(optimality.balanced&&optimality.search_window_seconds>0){
        std::cerr<<"--optimality-balanced conflicts with a positive --optimality-search-window\n";
        delete m_ls;return 2;
    }
    if(optimality.objective_slice&&!optimality.enabled){
        std::cerr<<"--objective-slice requires --prove-optimal\n";
        delete m_ls;return 2;
    }
    if(optimality.sls_guided_slice&&!optimality.objective_slice){
        std::cerr<<"--sls-guided-slice requires --objective-slice\n";delete m_ls;return 2;
    }
    if(optimality.objective_activity!=nia::OmtObjectiveActivity::off
        &&(!optimality.enabled||optimality.independent_optimize)){
        std::cerr<<"--objective-activity requires coupled finite proofs\n";delete m_ls;return 2;
    }
    if(slice_budget_given&&!optimality.objective_slice){
        std::cerr<<"--objective-slice-budget requires --objective-slice\n";delete m_ls;return 2;
    }
    if(optimality.isolate_exchange_context&&(!optimality.enabled||(!optimality.smt_exchange&&!optimality.objective_slice))){
        std::cerr<<"--isolate-exchange-context requires --prove-optimal and an exchange backend\n";delete m_ls;return 2;
    }
    if(optimality.slack_repair&&!optimize){
        std::cerr<<"--slack-repair requires --optimize\n";delete m_ls;return 2;
    }
    if(optimality.smt_exchange&&!optimality.enabled){
        std::cerr<<"--smt-exchange requires --prove-optimal\n";
        delete m_ls;return 2;
    }
#ifdef NIA_LS_EMBEDDED
    // Keep HEAD's flag-validation order. The frontend only inspects metadata
    // and writes exports after those checks, before any legacy writer runs.
    if(embedded_before_input&&*embedded_before_input){
        try{(*embedded_before_input)();}
        catch(...){delete m_ls;throw;}
    }
#endif
    // Versioned OMT input has an exact reader and explicit execution modes.
    // Feasibility search never reports its first model as an optimum.
    std::ifstream input_probe(argv[1]);
    std::string input_kind;
    if(!input_probe || !(input_probe>>input_kind)){
        std::cerr<<"cannot read input: "<<argv[1]<<"\n";
        delete m_ls;return 2;
    }
    if(input_kind=="NIA_LS_OMT"){
        input_probe.clear();input_probe.seekg(0);
        std::string error;
        if(!m_ls->load_omt_instance(input_probe,error)){
            std::cerr<<"OMT import error: "<<error<<"\n";
            delete m_ls;return 2;
        }
        if(optimize){
            const double import_seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-invocation_began).count();
            const int result=nia::run_omt_optimization(*m_ls,argv[1],initialize_enabled,timeout_seconds,import_seconds,model_output,optimization_target,large_target,prove_unbounded?unbounded_threshold:"",optimality,trajectory);
            delete m_ls;return result;
        }
        if(first_solution){
            const double import_seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-invocation_began).count();
            const int result=nia::run_omt_first_solution(*m_ls,argv[1],initialize_enabled,timeout_seconds,import_seconds,model_output);
            delete m_ls;return result;
        }
        if(!import_only){
            std::cerr<<"OMT input loaded. Select --optimize to improve the objective, "
                       "--first-solution to find one feasible model, or --import-only to inspect the instance.\n";
            delete m_ls;return 2;
        }
        auto json_string=[](const std::string& value){
            std::ostringstream out;out<<'"';
            for(unsigned char ch:value){
                if(ch=='"' || ch=='\\')out<<'\\'<<char(ch);
                else if(ch<32)out<<"\\u"<<std::hex<<std::setw(4)<<std::setfill('0')<<unsigned(ch)<<std::dec;
                else out<<char(ch);
            }
            out<<'"';return out.str();
        };
        // print_128 predates this reader; handle INT128_MIN without signed negation.
        auto decimal=[](__int128 value){
            bool negative=value<0;
            unsigned __int128 magnitude=negative?0-static_cast<unsigned __int128>(value):static_cast<unsigned __int128>(value);
            std::string result;
            do{result.push_back(char('0'+magnitude%10));magnitude/=10;}while(magnitude);
            if(negative)result.push_back('-');
            std::reverse(result.begin(),result.end());return result;
        };
        std::set<int> objective_vars;
        unsigned long long max_degree=0;
        for(const auto& term:m_ls->_terms){
            unsigned long long degree=0;
            for(const auto& factor:term.var_epxs)degree+=factor.exponent;
            max_degree=std::max(max_degree,degree);
        }
        for(const auto& ct:m_ls->omt_objective_terms)
            for(const auto& factor:m_ls->_terms.at(ct.term_idx).var_epxs)objective_vars.insert(factor.var_index);
        std::cout<<"{\"status\":"<<json_string(m_ls->build_unsat?"preprocessing_unsat":"imported")
                 <<",\"source\":"<<json_string(m_ls->omt_source)
                 <<",\"direction\":"<<json_string(m_ls->omt_direction)
                 <<",\"original_objective\":"<<json_string(m_ls->omt_original_objective)
                 <<",\"variables\":"<<m_ls->_num_vars
                 <<",\"integer_variables\":"<<m_ls->_num_nia_vars
                 <<",\"boolean_variables\":"<<m_ls->bool_var_vec.size()
                 <<",\"literals\":"<<m_ls->_num_lits
                 <<",\"clauses\":"<<m_ls->_num_clauses
                 <<",\"monomials\":"<<m_ls->_terms.size()
                 <<",\"max_degree\":"<<max_degree
                 <<",\"objective_constant\":"<<json_string(decimal(m_ls->omt_objective_constant))
                 <<",\"objective_terms\":"<<m_ls->omt_objective_terms.size()
                 <<",\"objective_variables\":[";
        bool first=true;
        for(int id:objective_vars){
            if(!first)std::cout<<',';
            first=false;std::cout<<json_string(m_ls->_vars.at(id).var_name);
        }
        std::cout<<"],\"native_solver_state\":true,\"search_started\":false}\n";
        delete m_ls;return 0;
    }
    if(first_solution || optimize){
        std::cerr<<"--first-solution/--optimize requires NIA_LS_OMT input; convert SMT2 first\n";
        delete m_ls;return 2;
    }
    if(import_only){
        std::cerr<<"--import-only requires NIA_LS_OMT input; convert SMT2 with converter/omt_to_ls.py first\n";
        delete m_ls;return 2;
    }
    if(input_kind.empty() || input_kind[0]<'0' || input_kind[0]>'9'){
        std::cerr<<"expected legacy NIA_LS input or NIA_LS_OMT; convert SMT2 with converter/omt_to_ls.py first\n";
        delete m_ls;return 2;
    }
    auto write_model=[&](const std::map<std::string,std::string>& values){
        if(model_output.empty())return true;
        std::ofstream out(model_output);
        for(const auto& entry:values)out<<entry.first<<'\t'<<entry.second<<'\n';
        if(!out){std::cerr<<"cannot write model\n";return false;}
        return true;
    };
    m_ls->_cutoff=timeout_seconds;
    std::cerr<<"lia_backend=sls\n";
    if(initialize_enabled){
        nia::initial_model initial;
        if(nia::make_progressive_initial_model(argv[1],10.0,initial)){
            std::cerr<<"pipeline_stage=full\n";
            std::cerr<<"linear_initialization=validated seconds="<<initial.seconds
                     <<" bounded_variables="<<initial.bounded_variables<<"\n";
            if(!write_model(initial.values)){delete m_ls;return 2;}
            std::cout<<"sat"<<std::endl;
            delete m_ls;
            return 0;
        }
        m_ls->progressive_values=std::move(initial.values);
        std::cerr<<"pipeline_stage=local saved_candidate="<<(!m_ls->progressive_values.empty())<<"\n";
    }
    string in_string;
    uint64_t num_lits;
    freopen(argv[1],"r",stdin);
    cin>>num_lits;
    m_ls->make_lits_space(num_lits);//此处需要设定lits数量
    getline(cin,in_string);
    getline(cin, in_string);
    while(in_string!="0"){
        m_ls->build_lits(in_string);//传入string到lits
        getline(cin,in_string);
    }
    int size;
    cin>>size;
    std::vector<std::vector<int> > vec;
    vec.resize(size);
    int size_now=0;
    while(size_now<size){
        cin>>in_string;
        if(in_string=="(")continue;
        else if(in_string==")"){size_now++;}
        else{vec[size_now].push_back(atoi(in_string.c_str()));}
    }
    size=0;
    cin>>size;
    for(;size>0;size--){
        std::string v_name;
        int val;
        cin>>v_name;
        cin>>val;
        restored_md[v_name]=val;
    }
    m_ls->build_instance(vec);//传入一个vector<vector<int> >
    // m_ls->construct_solution();
    // m_ls->print_formula();
//    m_ls->print_formula_pbs();
    bool is_sat = m_ls->local_search();
    std::cerr<<"search_result search_sat="<<is_sat<<" steps="<<(m_ls->build_unsat?0:m_ls->_step)<<"\n";
    if(is_sat && !model_output.empty()){
        std::map<std::string,std::string> values;
        for(const auto& var:m_ls->_vars){
            auto index=m_ls->name2var.at(var.var_name);
            values[var.var_name]=var.is_nia?m_ls->print_128(m_ls->_solution[index]):(m_ls->_solution[index]>0?"true":"false");
        }
        for(const auto& var:m_ls->_resolution_vars)
            if(!var.is_nia && !values.count(var.var_name))values[var.var_name]=var.up_bool>0?"true":"false";
        if(!write_model(values)){delete m_ls;return 2;}
    }
    std::cout << (is_sat ? "sat" : "unknown") << std::endl;
    // string var_value;
    // string var_name="tmp189__global__428__instrumented__";
    // m_ls->print_var_solution(var_name, var_value);
    delete m_ls;
    // std::cout<<var_name<<" : "<<var_value<<endl;
    return 0;
}
}
#ifdef NIA_LS_EMBEDDED
namespace nia { namespace embedded {
int run_native_cli(int argc,char* argv[],double imported,const std::function<void()>& before_input) {
    struct Restore {
        double previous;
        const std::function<void()>* previous_hook;
        ~Restore(){embedded_import_seconds=previous;embedded_before_input=previous_hook;}
    } restore{embedded_import_seconds,embedded_before_input};
    embedded_import_seconds=imported;
    embedded_before_input=&before_input;
    call::Call_fun c;
    return c.func(argc,argv);
}
}}
#else
using namespace call;
int main(int argc,char *argv[]){
    Call_fun c;
    return c.func(argc,argv);
}
#endif
