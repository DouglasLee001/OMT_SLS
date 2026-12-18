#include "../src/nia_omt_cutset.h"
#include <algorithm>
#include <chrono>
#include <limits>
#include <iostream>
#include <stdexcept>

namespace {
void check(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}
void finite_bilinear_unsat() {
    z3::context c; auto x=c.int_const("x"),y=c.int_const("y");
    z3::expr_vector f(c); f.push_back(x>=2);f.push_back(x<=4);
    f.push_back(y>=3);f.push_back(y<=7);f.push_back(x*y<6);
    const auto r=nia::solve_omt_finite_cutset(c,f,5);
    check(r.applicable&&r.answer==z3::unsat,"finite bilinear cover must prove UNSAT");
}
void symbolic_cover_keeps_integer_conditionals_and_shared_factors() {
    z3::context c;
    const auto x=c.int_const("x"), y=c.int_const("y");
    const auto b=c.bool_const("b");
    const auto term=x*z3::ite(b,y,y+1);
    z3::expr_vector f(c);
    f.push_back(x>=2);
    f.push_back(x<=3);
    f.push_back(y>=3);
    f.push_back(term<6);
    const auto result=nia::refute_omt_symbolic_cover(f,2);
    check(result.proved&&result.exact_products==1,"symbolic cover must prove the conditional product bound");
    check(!result.script.empty()&&!result.certificate.empty(),"symbolic proof must include replay data");
    f.pop_back();
    f.push_back(term<7);
    for(unsigned i=0;i<32;++i)
        f.push_back(c.int_const(("omt-finite-product!"+std::to_string(i)).c_str())==0);
    check(!nia::refute_omt_symbolic_cover(f,2).proved,"auxiliary symbols must preserve a feasible strict query");
    check(!nia::refute_omt_symbolic_cover(f,0).proved,"zero symbolic allowance cannot authorize a proof");
}
void product_threshold_preserves_shifted_signs_and_negated_atoms() {
    z3::context c;
    const auto x=c.int_const("x"), y=c.int_const("y"), cost=c.int_const("cost");
    z3::expr_vector f(c);
    f.push_back(x>=3);
    f.push_back(y>=4);
    f.push_back(cost==-2*x*y+2*x+4*y-4);
    f.push_back(!(cost<=-6));
    const auto closure=nia::solve_omt_product_threshold(f,2);
    check(closure.proved&&closure.products>0&&closure.shifted_products>0,
          "shifted negative product returns an exact difference-logic proof");
    check(!closure.script.empty()&&closure.boxes>0,"quotient intervals emit replayable bounds");
    f.pop_back();
    f.push_back(!(cost<=-7));
    check(!nia::solve_omt_product_threshold(f,2).proved,"strict comparison keeps the negative endpoint");
    check(!nia::solve_omt_product_threshold(f,0).proved,"expired quotient allowance cannot prove UNSAT");
}
void product_threshold_handles_a_shifted_square_in_a_boolean_branch() {
    z3::context c;
    const auto x=c.int_const("x");
    const auto b=c.bool_const("b");
    z3::expr_vector f(c);
    f.push_back(b||x>=3);
    f.push_back(!b);
    f.push_back(x*x-2*x+1<4);
    const auto closure=nia::solve_omt_product_threshold(f,2);
    check(closure.proved&&closure.products>0,"shifted square compiles to an exact integer interval");
    f.pop_back();
    f.push_back(x*x-2*x+1<5);
    check(!nia::solve_omt_product_threshold(f,2).proved,"square comparison retains its feasible endpoint");
}
void product_threshold_rounds_each_negative_difference_atom() {
    z3::context c;
    const auto x=c.int_const("x"), y=c.int_const("y"), z=c.int_const("z");
    z3::expr_vector f(c);
    f.push_back(-2*x+2*y+1<=0);
    f.push_back(-3*y+3*z+2<0);
    f.push_back(-4*x+4*z+7<=0);
    f.push_back(z>=2);
    f.push_back(x<=8);
    f.push_back(x*y<12);
    check(nia::solve_omt_product_threshold(f,2).proved,"negative difference rows round to their integer endpoints");
    f.pop_back();
    f.push_back(x*y<13);
    check(!nia::solve_omt_product_threshold(f,2).proved,"the nearest feasible integer endpoint remains");
}
void product_threshold_restores_the_eliminated_objective_in_a_sat_model() {
    z3::context c;
    const auto x=c.int_const("x"), y=c.int_const("y"), cost=c.int_const("cost");
    z3::expr_vector f(c);
    f.push_back(x>=3);
    f.push_back(y>=4);
    f.push_back(cost==-2*x*y+2*x+4*y-4);
    f.push_back(cost>-7);
    const auto result=nia::solve_omt_product_threshold(f,2,true);
    check(!result.proved&&bool(result.model),"satisfiable difference query returns a source model");
    for (const auto& assertion:f)
        check(result.model->eval(assertion,true).is_true(),"reconstructed model satisfies every source assertion");
    check(result.model->eval(cost,true).get_numeral_int()==-6,"the model converter restores the source objective");
    check(!nia::solve_omt_product_threshold(f,2).model,"disabling model handoff preserves proof-only behavior");
}
void restores_fixed_symbols_in_sat_model() {
    z3::context c;auto x=c.int_const("x"),y=c.int_const("y"),cost=c.int_const("cost");
    auto b=c.bool_const("branch");z3::expr_vector f(c);
    f.push_back(x>=-2);f.push_back(x<=2);f.push_back(y>=1);f.push_back(y<=3);
    f.push_back(cost==x*y);f.push_back(cost<-2);f.push_back(b||(x==2));
    const auto r=nia::solve_omt_finite_cutset(c,f,5);
    check(r.applicable&&r.answer==z3::sat&&r.model,"finite SAT leaf must return its model");
    for(auto e:f)check(r.model->eval(e,true).is_true(),"SAT source model must satisfy every original assertion");
    check(r.model->eval(x,true).is_numeral()&&r.model->eval(y,true).is_numeral(),"fixed source symbols must have values");
}
void simplex_pruning_preserves_large_cartesian_cover() {
    z3::context c;z3::expr_vector vars(c),f(c);auto sum=c.int_val(0),objective=c.int_val(0);
    for(unsigned i=0;i<10;++i){vars.push_back(c.int_const(("n"+std::to_string(i)).c_str()));
        f.push_back(vars[i]>=0);f.push_back(vars[i]<=5);sum=sum+vars[i];}
    for(unsigned i=0;i<10;++i)for(unsigned j=i+1;j<10;++j)objective=objective+vars[i]*vars[j];
    f.push_back(sum==5);f.push_back(objective>10);
    const auto r=nia::solve_omt_finite_cutset(c,f,20);
    check(r.applicable&&r.answer==z3::unsat,"sum-pruned finite cover must prove the multi-affine optimum");
    check(r.branches<=2002,"linear sum pruning must retain a 6^9 raw cover with only 2002 feasible prefixes");
}
void strict_negative_bounds_are_rounded_exactly() {
    z3::context c;auto x=c.int_const("x"),y=c.int_const("y");z3::expr_vector f(c);
    f.push_back(2*x>-7);f.push_back(3*x<-2);f.push_back(y==1);f.push_back(x*x<1);
    const auto r=nia::solve_omt_finite_cutset(c,f,5);
    check(r.applicable&&r.answer==z3::unsat,"strict bounds with negative division must round outward correctly");
}
void disjunction_does_not_give_unconditional_bounds() {
    z3::context c;auto x=c.int_const("x");auto b=c.bool_const("b");z3::expr_vector f(c);
    f.push_back((x<=1)||b);f.push_back((x>=0)||b);f.push_back(x*x>4);
    const auto r=nia::solve_omt_finite_cutset(c,f,5);
    check(!r.applicable&&r.answer==z3::unknown,"disjunctive bounds cannot restrict the cover");
}
void disjunctive_propagation_uses_only_bounds_shared_by_surviving_branches() {
    z3::context c;
    auto x=c.int_const("x"),y=c.int_const("y"),z=c.int_const("z");
    z3::expr_vector f(c);
    f.push_back((x>=1)||(y>=1));
    f.push_back(x<=0);
    f.push_back(y<=0);
    f.push_back(z*z==1);
    const auto reduced=nia::solve_omt_finite_cutset(c,f,1,true);
    check(reduced.answer==z3::unsat&&reduced.joined_disjunctions>0&&reduced.branches==0,
          "both alternatives contradict the necessary integer intervals before variable enumeration");

    z3::expr_vector g(c);
    g.push_back(((x>=1)&&(y==1))||((x>=2)&&(y==2)));
    g.push_back(x<=2);
    g.push_back(x*x<1);
    const auto covered=nia::solve_omt_finite_cutset(c,g,1,true);
    check(covered.answer==z3::unsat&&covered.joined_disjunctions>0,
          "the union of each possible alternative bounds enough variables for an exact finite cover");

    z3::expr_vector fallback(c);
    const auto b=c.bool_const("b");
    fallback.push_back((x<=1)||b);
    fallback.push_back(x*x>4);
    fallback.push_back(x>=3);
    const auto surviving=nia::solve_omt_finite_cutset(c,fallback,1,true);
    check(surviving.answer!=z3::unsat,
          "a surviving Boolean alternative without an upper bound cannot close a feasible region");
}
void unbounded_factor_can_remain_linear() {
    z3::context c;auto x=c.int_const("x"),y=c.int_const("y");z3::expr_vector f(c);
    f.push_back(x>=1);f.push_back(x<=2);f.push_back(y>=3);f.push_back(x*y<3);
    const auto r=nia::solve_omt_finite_cutset(c,f,5);
    check(r.applicable&&r.answer==z3::unsat,"bounded cutset may leave an unbounded linear variable");
}
void exhausted_budget_is_never_a_proof() {
    z3::context c;auto x=c.int_const("x");z3::expr_vector f(c);
    f.push_back(x>=0);f.push_back(x<=2);f.push_back(x*x<0);
    const auto r=nia::solve_omt_finite_cutset(c,f,0);
    check(r.answer==z3::unknown&&!r.model,"zero allowance cannot authorize UNSAT or SAT");
}
void degree_cover_handles_powers_and_three_factors() {
    z3::context c;auto x=c.int_const("x"),y=c.int_const("y"),z=c.int_const("z");
    z3::expr_vector f(c);for(auto v:{x,y,z}){f.push_back(v>=1);f.push_back(v<=2);}
    f.push_back(x*y*z<1);
    const auto r=nia::solve_omt_finite_cutset(c,f,5);
    check(r.applicable&&r.answer==z3::unsat,"three-factor terms require enough fixed variables to become linear");
    z3::expr_vector g(c);g.push_back(x>=1);g.push_back(x<=2);g.push_back(y>=1);g.push_back(x*y*y<1);
    const auto s=nia::solve_omt_finite_cutset(c,g,5);
    check(!s.applicable&&s.answer==z3::unknown,"fixing x does not eliminate the unbounded square in x*y*y");
}
void accepts_persistent_infinite_allowance() {
    z3::context c;auto x=c.int_const("x");z3::expr_vector f(c);
    f.push_back(x>=-2);f.push_back(x<=2);f.push_back(x*x<0);
    const auto r=nia::solve_omt_finite_cutset(c,f,std::numeric_limits<double>::infinity());
    check(r.applicable&&r.answer==z3::unsat,"persistent parent-controlled workers accept infinite internal allowance");
}
void negative_boundary_sat_is_not_pruned() {
    z3::context c;auto x=c.int_const("x");z3::expr_vector f(c);
    f.push_back(!(2*x<=-5));f.push_back(x<0);f.push_back(x*x>3);
    const auto r=nia::solve_omt_finite_cutset(c,f,5);
    check(r.applicable&&r.answer==z3::sat&&r.model,"negated strict bounds must retain the feasible negative endpoint");
    check(r.model->eval(x,true).get_numeral_int()==-2,"negative endpoint must be restored exactly");
}
void polynomial_covers_match_independent_enumeration() {
    for(int seed=0;seed<16;++seed){
        const int a=seed%5-2,b=seed%7-3,d=seed%3-1,e=seed%4-2;
        int best=-100000;
        for(int x=0;x<=2;++x)for(int y=0;y<=2;++y)for(int z=0;z<=2;++z)
            best=std::max(best,a*x*x+b*x*y+d*y*z+e*x*y*z);
        z3::context c;auto x=c.int_const("x"),y=c.int_const("y"),z=c.int_const("z");
        auto value=a*x*x+b*x*y+d*y*z+e*x*y*z;
        for(bool satisfiable:{false,true}){
            z3::expr_vector f(c);for(auto v:{x,y,z}){f.push_back(v>=0);f.push_back(v<=2);}
            f.push_back(satisfiable?value>=best:value>best);
            const auto r=nia::solve_omt_finite_cutset(c,f,5);
            if(!r.applicable||r.answer!=(satisfiable?z3::sat:z3::unsat))
                std::cerr<<"seed="<<seed<<" sat="<<satisfiable<<" expected="<<best
                         <<" answer="<<r.answer<<" applicable="<<r.applicable<<" reason="<<r.reason<<'\n';
            check(r.applicable&&r.answer==(satisfiable?z3::sat:z3::unsat),"finite polynomial cover must agree with exhaustive integer truth");
            if(r.model)for(auto atom:f)check(r.model->eval(atom,true).is_true(),"enumeration SAT model must satisfy original polynomial");
        }
    }
}
void linear_propagation_matches_independent_enumeration() {
    for(int seed=0;seed<48;++seed){
        const int a=seed%5-2,b=(seed/2)%5-2,d=(seed/3)%5-2,rhs=seed%7-3;
        int best=-100000;
        for(int x=-2;x<=2;++x)for(int y=-2;y<=2;++y)for(int z=-2;z<=2;++z)
            if(a*x+b*y+d*z<rhs&&x-y>=-1&&((y+z<=1)||(x>0)))best=std::max(best,x*x-x*y+y*z);
        z3::context c;auto x=c.int_const("x"),y=c.int_const("y"),z=c.int_const("z");
        for(bool at_optimum:{false,true}){
            z3::expr_vector f(c);for(auto v:{x,y,z}){f.push_back(v>=-2);f.push_back(v<=2);}
            f.push_back(a*x+b*y+d*z<rhs);f.push_back(x-y>=-1);f.push_back((y+z<=1)||(x>0));
            auto objective=x*x-x*y+y*z;f.push_back(at_optimum?objective>=best:objective>best);
            const auto r=nia::solve_omt_finite_cutset(c,f,5);
            const bool sat=at_optimum&&best!=-100000;
            if(!r.applicable||r.answer!=(sat?z3::sat:z3::unsat))
                std::cerr<<"linear seed="<<seed<<" optimum="<<at_optimum<<" answer="<<r.answer<<" reason="<<r.reason<<'\n';
            check(r.applicable&&r.answer==(sat?z3::sat:z3::unsat),"mixed-sign linear pruning must match exhaustive integer truth");
            if(r.model)for(auto atom:f)check(r.model->eval(atom,true).is_true(),"pruned SAT model must satisfy every original row");
        }
    }
}
void propagated_domains_need_no_explicit_upper_bounds() {
    z3::context c;auto x=c.int_const("x"),y=c.int_const("y"),z=c.int_const("z");z3::expr_vector f(c);
    for(auto v:{x,y,z})f.push_back(v>=0);
    f.push_back(x+y+z==4);f.push_back(x*y+x*z+y*z>5);
    const auto r=nia::solve_omt_finite_cutset(c,f,5);
    check(r.applicable&&r.answer==z3::unsat,"entailed sum bounds must supply the finite cutset domains");
}
void large_exact_endpoints_do_not_overflow() {
    z3::context c;auto x=c.int_const("x"),y=c.int_const("y");
    auto base=c.int_val("1000000000000000000000000000000");z3::expr_vector f(c);
    f.push_back(x>=base);f.push_back(x<=base+2);f.push_back(y>=-1);f.push_back(y<=1);f.push_back((x-base)*y>2);
    const auto r=nia::solve_omt_finite_cutset(c,f,5);
    check(r.applicable&&r.answer==z3::unsat,"small domains at arbitrary-precision endpoints stay exact");
}
void expensive_binary_cover_falls_back() {
    z3::context c;z3::expr_vector vars(c),f(c);auto objective=c.int_val(0);
    for(unsigned i=0;i<80;++i){vars.push_back(c.int_const(("b"+std::to_string(i)).c_str()));f.push_back(vars[i]>=0);f.push_back(vars[i]<=1);}
    for(unsigned i=1;i<80;++i)objective=objective+vars[i-1]*vars[i];
    f.push_back(objective>0);
    const auto r=nia::solve_omt_finite_cutset(c,f,2);
    check(!r.applicable&&r.answer==z3::unknown,"an impractical binary cover must fall back before proof traversal");
}
void one_sided_bound_cycle_returns_promptly() {
    z3::context c;auto x=c.int_const("x"),y=c.int_const("y");z3::expr_vector f(c);
    f.push_back(x<=0);f.push_back(x-y<=-1);f.push_back(y-x<=0);f.push_back(x*x>1);
    const auto began=std::chrono::steady_clock::now();
    const auto r=nia::solve_omt_finite_cutset(c,f,2);
    const double elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-began).count();
    check(!r.applicable&&r.answer==z3::unknown&&elapsed<1,"one-sided propagation cycle must not consume the proof allowance");
}
void finite_guard_specializes_the_cover() {
    z3::context c;
    auto gate=c.int_const("mode"),u=c.int_const("unbounded"),x=c.int_const("x"),y=c.int_const("y");
    for (bool satisfiable : {false, true}) {
        z3::expr_vector f(c);
        f.push_back(gate>=0);f.push_back(gate<=1);
        f.push_back(y<=3);
        f.push_back(((gate==0)&&(u*u==1))||((gate==1)&&(x>=1)));
        f.push_back((gate==1)||(y>3));
        f.push_back(x<(satisfiable?2:1));
        const auto result=nia::solve_omt_finite_cutset(c,f,5);
        check(result.applicable&&result.answer==(satisfiable?z3::sat:z3::unsat),
              "complete guard cover must specialize away the dead unbounded square");
        if (satisfiable) {
            check(bool(result.model),"specialized SAT branch must retain its model");
            for (auto assertion:f) check(result.model->eval(assertion,true).is_true(),
                                         "guard model must satisfy the unspecialized formula");
        }
    }
}
void live_uncovered_guard_is_not_an_unsat_proof() {
    z3::context c;
    auto gate=c.int_const("mode"),u=c.int_const("unbounded"),x=c.int_const("x");
    z3::expr_vector f(c);
    f.push_back(gate>=0);f.push_back(gate<=1);
    f.push_back(((gate==0)&&(u*u==1))||((gate==1)&&(x>=1)));
    f.push_back(x<1);
    const auto result=nia::solve_omt_finite_cutset(c,f,5);
    check(result.answer==z3::unknown&&!result.model,
          "one dead guard cannot turn another uncovered branch into a proof");
}
void nested_boolean_guards_cover_both_values() {
    z3::context c;
    auto b=c.bool_const("b"),d=c.bool_const("d");
    auto x=c.int_const("x"),u=c.int_const("unbounded");
    z3::expr_vector f(c);
    f.push_back(b||d||(u*u==1));
    f.push_back(b||d);
    f.push_back(!b||(x>=1));
    f.push_back(!d||(x>=1));
    f.push_back(x<1);
    const auto result=nia::solve_omt_finite_cutset(c,f,5);
    check(result.answer==z3::unsat&&result.guard_splits>=2,
          "nested Boolean guard coverage must check both values of each live split");
}
}
int main(){try{
    finite_bilinear_unsat();restores_fixed_symbols_in_sat_model();
    symbolic_cover_keeps_integer_conditionals_and_shared_factors();
    product_threshold_preserves_shifted_signs_and_negated_atoms();
    product_threshold_handles_a_shifted_square_in_a_boolean_branch();
    product_threshold_rounds_each_negative_difference_atom();
    product_threshold_restores_the_eliminated_objective_in_a_sat_model();
    simplex_pruning_preserves_large_cartesian_cover();strict_negative_bounds_are_rounded_exactly();
    disjunction_does_not_give_unconditional_bounds();unbounded_factor_can_remain_linear();
    disjunctive_propagation_uses_only_bounds_shared_by_surviving_branches();
    exhausted_budget_is_never_a_proof();
    degree_cover_handles_powers_and_three_factors();accepts_persistent_infinite_allowance();
    negative_boundary_sat_is_not_pruned();polynomial_covers_match_independent_enumeration();
    linear_propagation_matches_independent_enumeration();propagated_domains_need_no_explicit_upper_bounds();
    large_exact_endpoints_do_not_overflow();
    expensive_binary_cover_falls_back();one_sided_bound_cycle_returns_promptly();
    finite_guard_specializes_the_cover();live_uncovered_guard_is_not_an_unsat_proof();
    nested_boolean_guards_cover_both_values();
    std::cout<<"finite cutset proof tests passed\n";return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
