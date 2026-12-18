#include "../src/nia_ls.h"
#include "../src/nia_omt_input.h"
#include "../src/nia_omt_unbounded.h"
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <set>
#include <sstream>

namespace {
using Values = std::vector<__int128_t>;
int failures = 0;
void check(bool condition, const std::string& message) {
    if (!condition) { ++failures; std::cerr << "FAIL: " << message << '\n'; }
}
mpz_class exact(__int128_t x) { return mpz_class(nia::format_omt_integer(x)); }
std::vector<std::string> array(const std::string& json, const std::string& key) {
    std::vector<std::string> values;
    auto at = json.find("\"" + key + "\":[");
    if (at == std::string::npos) return values;
    at = json.find('[', at) + 1;
    auto end = json.find(']', at);
    std::string body = json.substr(at, end - at);
    for (char& ch : body) if (ch == '"' || ch == ',') ch = ' ';
    std::istringstream input(body); std::string value;
    while (input >> value) values.push_back(value);
    return values;
}
std::string field(const std::string& json, const std::string& key) {
    const std::string marker = "\"" + key + "\":\"";
    auto at = json.find(marker);
    if (at == std::string::npos) return "";
    at += marker.size();
    return json.substr(at, json.find('"', at) - at);
}
mpz_class polynomial(const nia::ls_solver& s, __int128_t key,
                     const std::vector<nia::coff_term>& terms, const std::vector<mpz_class>& x) {
    mpz_class value = exact(key);
    for (auto ct : terms) {
        mpz_class product = exact(ct.coff);
        bool zero = false;
        for (auto f : s._terms[ct.term_idx].var_epxs) zero |= x[f.var_index] == 0;
        if (zero) continue;
        for (auto f : s._terms[ct.term_idx].var_epxs) {
            mpz_class power; mpz_pow_ui(power.get_mpz_t(), x[f.var_index].get_mpz_t(), f.exponent);
            product *= power;
        }
        value += product;
    }
    return value;
}
bool truth(const nia::ls_solver& s, int id, const std::vector<mpz_class>& x) {
    const auto& p = s._lits[std::abs(id)]; bool positive;
    if (!p.is_nia_lit) positive = x[size_t(p.delta)] == 1;
    else { auto q = polynomial(s, p.key, p.coff_terms, x); positive = p.is_equal ? q == 0 : q <= 0; }
    return positive == (id > 0);
}
void validate_certificate(const nia::ls_solver& s, const Values& base, const nia::OmtUnboundedResult& r) {
    check(r.status == "proved", "validated certificate reports proof status");
    check(r.certificate_json.find("\"kind\":\"lia_ray\"") != std::string::npos &&
          r.certificate_json.find("\"version\":1") != std::string::npos, "versioned native LIA ray certificate");
    auto b = array(r.certificate_json, "base"), d = array(r.certificate_json, "direction");
    check(b.size() == base.size() && d.size() == base.size(), "certificate uses all native variable indices");
    if (b.size() != base.size() || d.size() != base.size()) return;
    std::vector<mpz_class> origin, direction;
    for (size_t v = 0; v < base.size(); ++v) {
        origin.emplace_back(b[v]); direction.emplace_back(d[v]);
        check(origin.back() == exact(base[v]), "certificate retains exact base values");
        if (!s._vars[v].is_nia) check(direction.back() == 0 && (origin.back() == 1 || origin.back() == -1), "Boolean branch stays fixed");
    }
    for (auto v : array(r.certificate_json, "fixed")) {
        size_t id = std::stoull(v);
        check(id < base.size() && s._vars[id].is_nia && direction[id] == 0, "fixed integer has zero direction");
    }
    std::set<int> selected;
    for (auto id : array(r.certificate_json, "literals")) selected.insert(std::stoi(id));
    for (const auto& c : s._clauses) {
        bool covered = false;
        for (int id : c.literals) covered |= selected.count(id) && truth(s, id, origin);
        check(covered, "every complete native hard clause has a selected true signed literal");
    }
    const auto initial = polynomial(s, s.omt_objective_constant, s.omt_objective_terms, origin);
    const auto slope_text = field(r.certificate_json, "objective_slope");
    check(!slope_text.empty(), "certificate declares its exact objective slope");
    mpz_class declared_slope(slope_text.empty() ? "0" : slope_text);
    check(s.omt_direction == "max" ? declared_slope >= 1 : declared_slope <= -1, "declared slope has the improving sign");
    for (const std::string& time : {std::string("0"), std::string("1"), std::string("103"), std::string("1000000000000000000000000000000")}) {
        mpz_class t(time); std::vector<mpz_class> point;
        for (size_t v = 0; v < base.size(); ++v) point.emplace_back(origin[v] + t * direction[v]);
        for (const auto& c : s._clauses) {
            bool sat = false; for (int id : c.literals) sat |= truth(s, id, point);
            check(sat, "independently evaluated full hard CNF holds far along ray");
        }
        for (int id : selected) check(truth(s, id, point), "all selected conjuncts survive along ray");
        auto obj = polynomial(s, s.omt_objective_constant, s.omt_objective_terms, point);
        check(obj == initial + t * declared_slope, "declared slope equals the original objective along the ray");
        check(t == 0 ? obj == initial : (s.omt_direction == "max" ? obj > initial : obj < initial), "exact original objective improves along ray");
    }
}
struct Fixture {
    nia::ls_solver s{9, 0, true}; Values base;
    Fixture(const std::string& sorts, const std::vector<std::string>& literals,
            const std::vector<std::vector<int>>& clauses, const std::string& objective,
            Values values, const std::string& direction = "max") : base(std::move(values)) {
        std::ostringstream text;
        text << "NIA_LS_OMT 1\nSTATUS ready\nSOURCE -\nORIGINAL_OBJECTIVE 78\nDIRECTION " << direction << "\nVARIABLES " << sorts.size() << '\n';
        for (size_t i = 0; i < sorts.size(); ++i) {
            std::string name = "v" + std::to_string(i); text << i << ' ' << sorts[i] << ' ';
            const char* hex = "0123456789abcdef";
            for (unsigned char ch : name) text << hex[ch >> 4] << hex[ch & 15];
            text << '\n';
        }
        text << "LITERALS " << literals.size() << '\n';
        for (size_t i = 0; i < literals.size(); ++i) text << i + 1 << ' ' << literals[i] << '\n';
        text << "CLAUSES " << clauses.size() << '\n';
        for (auto c : clauses) { text << c.size(); for (int id : c) text << ' ' << id; text << '\n'; }
        text << "OBJECTIVE " << objective << "\nEND\n";
        std::istringstream input(text.str()); std::string error;
        check(s.load_omt_instance(input, error), "real native fixture imports: " + error);
    }
    nia::OmtUnboundedResult run(bool expected, const std::string& name,
                              const nia::OmtUnboundedSearchHints* hints = nullptr) {
        auto rng = s.mt; auto solution = s._solution; auto previous = base;
        auto r = nia::prove_omt_unbounded(s, base, 1.0, hints);
        check(r.proved == expected, name + ": expected proof=" + std::to_string(expected) + ", got " + r.status);
        check(s.mt == rng && s._solution == solution && base == previous, "proof leaves source solver, seed and caller RNG untouched");
        check(r.status == "proved" || r.status == "not_found" || r.status == "budget" || r.status == "unknown", "status uses the public contract");
        if (r.proved) {
            check(r.queries > 0 && r.direction_backend == "sls", "proof reports its successful SLS direction query");
            validate_certificate(s, base, r);
        } else check(r.certificate_json == "null", "unsuccessful probes never emit a certificate");
        return r;
    }
};
void mask_trajectory() {
    // (x=y or x=z) and y<=1. The complete direction fails and reactivating
    // both y and z on the first failed clause fails again. Only keep x and z.
    Fixture choice("III", {"E 0 2 1 1 0 1 -1 1 1 1", "E 0 2 1 1 0 1 -1 1 2 1", "L -1 1 1 1 1 1"},
                   {{1,2},{3}}, "0 1 1 1 0 1", {1,1,1});
    const Values prior{0,0,0};
    check(!nia::prove_omt_projected_trajectory_ray(choice.s, prior, choice.base, 1, 8).proved,
          "restoring both alternatives is too restrictive");
    auto proof=nia::prove_omt_mask_trajectory_ray(choice.s, prior, choice.base, 1);
    check(proof.proved && proof.direction_backend=="mask_trajectory", "keep the unblocked disjunct");
    check(!nia::prove_omt_mask_trajectory_ray(choice.s, prior, choice.base, 0).proved,
          "mask search must honor an expired budget");
    check(!nia::prove_omt_mask_trajectory_ray(choice.s, {0,2,0}, choice.base, 1).proved,
          "mask search must check the previous assignment");
    // Maximize x-y^2. Keeping the entire direction makes the objective diverge to -infinity.
    Fixture nonlinear("II", {"L 0 1 -1 1 0 1"}, {{1}}, "0 2 1 1 0 1 -1 1 1 2", {2,1});
    check(nia::prove_omt_mask_trajectory_ray(nonlinear.s, {0,0}, nonlinear.base, 1).proved,
          "allow removal of an objective coordinate");
    Fixture bounded("II", {"L -1 1 1 1 0 2"}, {{1}}, "0 1 1 1 0 1", {1,1});
    check(!nia::prove_omt_mask_trajectory_ray(bounded.s, {0,0}, bounded.base, 1).proved,
          "empty mask and bounded coordinate cannot certify");
    // Base y=0 exposes stale linear terms when a coordinate is deactivated.
    Fixture zero("II", {"L 0 1 1 1 1 1"}, {{1}}, "0 1 1 1 0 1", {1,0});
    check(nia::prove_omt_mask_trajectory_ray(zero.s, {0,-1}, zero.base, 1).proved,
          "freezing a zero coordinate must clear the old time polynomial");
}

void projected_trajectory() {
    Fixture spare("II", {"L -1 1 1 1 1 1"}, {{1}}, "0 1 1 1 0 1", {1,1});
    auto projected = nia::prove_omt_projected_trajectory_ray(spare.s, {0,0}, spare.base, 1.0, 0);
    check(projected.proved && projected.direction_backend == "projected_trajectory",
          "a bounded auxiliary displacement can be discarded");
    check(!nia::prove_omt_trajectory_ray(spare.s, {0,0}, spare.base, 1).proved,
          "the original two-coordinate direction hits the bound");
    check(!nia::prove_omt_projected_trajectory_ray(spare.s, {0,2}, spare.base, 1.0, 4).proved,
          "an invalid previous assignment is rejected");
    check(!nia::prove_omt_projected_trajectory_ray(spare.s, {2,0}, spare.base, 1.0, 4).proved,
          "the incumbent must have improved");
    check(!nia::prove_omt_projected_trajectory_ray(spare.s, {0,0}, spare.base, 0, 4).proved,
          "an exhausted time budget cannot certify");
    // x = z = w. Restore z, then w. Following the unrelated y would violate y <= 1.
    Fixture chain("IIII", {"E 0 2 1 1 0 1 -1 1 2 1", "E 0 2 1 1 2 1 -1 1 3 1", "L -1 1 1 1 1 1"},
                  {{1},{2},{3}}, "0 1 1 1 0 1", {2,1,2,2});
    const Values before{1,0,1,1};
    check(!nia::prove_omt_projected_trajectory_ray(chain.s, before, chain.base, 1, 1).proved,
          "one layer leaves a broken equality");
    auto restored = nia::prove_omt_projected_trajectory_ray(chain.s, before, chain.base, 1, 2);
    check(restored.proved && restored.direction_backend == "restored_trajectory",
          "restore only the two coordinates needed by the blocking clauses");
    Fixture limited("II", {"L -1 1 1 1 0 2"}, {{1}}, "0 1 1 1 0 1", {1,1});
    check(!nia::prove_omt_projected_trajectory_ray(limited.s, {0,0}, limited.base, 1, 8).proved,
          "a hard upper bound cannot be repaired with an unrelated coordinate");
    Fixture switcher("II", {"L 1 1 1 1 0 1", "L -3 1 -1 1 0 1", "L -1 1 1 1 1 1"},
                     {{1,2},{3}}, "0 1 1 1 0 1", {-2,1}, "min");
    check(nia::prove_omt_projected_trajectory_ray(switcher.s, {0,0}, switcher.base, 1, 0).proved,
          "negative optimization and disjunctions preserve polarity");
}

void linear_and_signed() {
    Fixture upper("I", {"L 0 1 1 1 0 1"}, {{-1}}, "0 1 1 1 0 1", {1});
    auto positive = upper.run(true, "negated inequality admits increasing ray");
    check(array(positive.certificate_json, "literals") == std::vector<std::string>{"-1"}, "certificate preserves inequality polarity");
    Fixture lower("I", {"L 0 1 1 1 0 1"}, {{1}}, "0 1 1 1 0 1", {-1}, "min");
    lower.run(true, "minimization ray decreases objective");
    Fixture equal("II", {"E 0 2 1 1 0 1 -1 1 1 1"}, {{1}}, "0 1 1 1 0 1", {3,3});
    equal.run(true, "linear equality couples direction components");
    for (bool positive_base : {false,true}) for (bool maximize : {false,true}) {
        Fixture unequal("I", {"E 0 1 1 1 0 1"}, {{-1}}, "0 1 1 1 0 1", {positive_base ? 1 : -1}, maximize ? "max" : "min");
        unequal.run(positive_base == maximize, "negated equality keeps the incumbent sign branch");
    }
}
void nonlinear_and_exact() {
    Fixture bilinear("III", {"E 0 2 1 2 0 1 1 1 -1 1 2 1"}, {{1}}, "0 1 1 1 2 1", {2,3,6});
    bilinear.run(true, "xy=z equality linearizes by fixing a nonobjective factor");
    Fixture objective("II", {}, {}, "0 1 1 2 0 1 1 1", {2,3});
    objective.run(true, "bilinear objective is linearized together with selected literals");
    Fixture zero("II", {"E 0 1 1 2 0 1 1 1000"}, {{1}}, "0 1 1 1 1 1", {0,7});
    zero.run(true, "fixed zero kills a high degree monomial");
    Fixture cancel("II", {"E 0 2 1 1 0 2 -1 1 0 2"}, {{1}}, "0 3 1 2 0 1 1 1 -1 2 0 1 1 1 1 1 0 1", {4,5});
    auto cancelled = cancel.run(true, "canonical cancellation precedes linearity checks");
    check(array(cancelled.certificate_json, "fixed").empty(), "cancelled nonlinear terms do not freeze useful variables");
    Fixture wide("III", {"E 0 2 1 1 0 1 -1 2 1 100 2 1"}, {{1}}, "0 1 1 1 0 1", {0,10,0});
    auto big = wide.run(true, "fixed high power produces arbitrary precision direction coefficients");
    auto dirs = array(big.certificate_json, "direction");
    check(!dirs.empty() && mpz_class(dirs[0]) > mpz_class("170141183460469231731687303715884105727"), "certificate direction exceeds signed 128 bits without truncation");
    Fixture alternate("II", {"E -2 1 1 1 1 1"}, {{1}}, "0 1 1 2 0 1 1 1", {3,2});
    auto retry = alternate.run(true, "alternate fixed set avoids anchoring only improving variable");
    check(retry.queries > 1, "failed greedy fixed set is followed by a different exact query");
    check(retry.fixed_set_adjustments > 0, "failed direction search adjusts the fixed set before proving a ray");
}
void search_guided_fixed_sets() {
    Fixture moving_x("II", {}, {}, "0 1 1 2 0 1 1 1", {2,3});
    nia::OmtUnboundedSearchHints hints;
    hints.improvement_activity = {100,0};
    hints.move_activity = {100,0};
    auto guided = moving_x.run(true, "improvement activity preserves the active objective factor", &hints);
    check(array(guided.certificate_json, "fixed") == std::vector<std::string>{"1"},
          "guided selection fixes stable y instead of repeatedly improving x");
    check(guided.guided_attempts > 0, "successful activity-guided fixed set is actually attempted");

    // Real counters can saturate during long searches. Extreme feedback must
    // remain an advisory ranking, never wrap and freeze the active variable.
    hints.improvement_activity = {std::numeric_limits<uint64_t>::max(),0};
    hints.move_activity = {std::numeric_limits<uint64_t>::max(),0};
    auto saturated = moving_x.run(true, "saturated activity remains safe soft guidance", &hints);
    check(array(saturated.certificate_json, "fixed") == std::vector<std::string>{"1"},
          "saturated pressure does not reverse the preferred fixed factor");
}
void exact_substitution_and_selection() {
    Fixture substituted("II", {"E 0 2 1 2 0 1 1 2 -2 1 1 2"}, {{1}}, "0 1 1 1 1 1", {2,3});
    substituted.run(true, "substitution cancels identical residual nonlinear monomials");
    Fixture zero_objective("II", {}, {}, "0 1 1 2 0 1 1 1", {0,1});
    zero_objective.run(true, "current zero does not erase an unfixed objective factor");
    Fixture choose_linear("I", {"L 1 1 -1 1 0 2", "L 0 1 -1 1 0 1"}, {{1,2}}, "0 1 1 1 0 1", {2});
    auto choice = choose_linear.run(true, "true linear disjunct is preferred over a nonlinear anchor");
    check(array(choice.certificate_json, "literals") == std::vector<std::string>{"2"}, "simpler chosen disjunct is explicitly certified");
    for (bool positive : {false,true}) {
        Fixture negative_equal("II", {"E -3 1 1 2 0 1 1 1"}, {{-1}}, "0 1 1 1 1 1", {1, positive ? 4 : 2}, positive ? "max" : "min");
        negative_equal.run(true, "negative bilinear equality preserves the exact nonzero sign branch");
    }
    Fixture coefficient("I", {}, {}, "0 1 -170141183460469231731687303715884105728 1 0 1", {0});
    auto boundary = coefficient.run(true, "minimum int128 objective coefficient is converted without signed overflow");
    check(boundary.certificate_json.find("\"objective_slope\":\"170141183460469231731687303715884105728\"") != std::string::npos,
          "objective slope stays arbitrary precision at the signed coefficient boundary");
    Fixture square_objective("I", {}, {}, "0 1 1 1 0 2", {1});
    square_objective.run(false, "unfixed objective square cannot be mislabeled a linear ray proof");
}
void incumbent_trajectory() {
    auto trajectory = [](const Fixture& fixture, const Values& previous, double seconds = 1.0) {
        const auto rng = fixture.s.mt;
        const auto solution = fixture.s._solution;
        auto result = nia::prove_omt_trajectory_ray(fixture.s, previous, fixture.base, seconds);
        check(fixture.s.mt == rng && fixture.s._solution == solution, "trajectory validation preserves solver state");
        if (result.proved) validate_certificate(fixture.s, fixture.base, result);
        else check(result.certificate_json == "null", "rejected trajectory carries no certificate");
        return result;
    };
    Fixture alternative("I", {"E -2 1 1 1 0 1", "L 0 1 -1 1 0 1"}, {{1,2}},
                        "0 1 1 1 0 1", {2});
    auto witness = trajectory(alternative, {1});
    check(witness.proved, "trajectory can select another invariant true clause witness");
    check(array(witness.certificate_json, "literals") == std::vector<std::string>{"2"},
          "trajectory uses the invariant inequality instead of the base equality");
    check(witness.queries == 0 && witness.direction_backend == "trajectory",
          "trajectory validation does not invoke a direction solver");

    Fixture coupled("III", {"E 0 2 1 2 0 1 2 1 -1 1 1 1"}, {{1}},
                    "0 1 1 1 1 1", {7,14,2});
    auto ray = trajectory(coupled, {1,2,2});
    check(ray.proved, "trajectory preserves coupled products with a constant factor");
    check(array(ray.certificate_json, "direction") == std::vector<std::string>{"1","2","0"},
          "trajectory extracts the primitive integer direction from both incumbents");
    check(array(ray.certificate_json, "fixed") == std::vector<std::string>{"2"},
          "a zero direction coordinate is fixed at its incumbent value");

    Fixture branch("IB", {"B 1", "L 0 1 1 1 0 1"}, {{1,2}}, "0 1 1 1 0 1", {2,1});
    auto changed_boolean = trajectory(branch, {0,-1});
    check(changed_boolean.proved && array(changed_boolean.certificate_json, "direction") ==
          std::vector<std::string>{"1","0"}, "trajectory keeps the current Boolean branch constant");

    Fixture bounded("I", {"L -10 1 1 1 0 1"}, {{1}}, "0 1 1 1 0 1", {6});
    check(!trajectory(bounded, {5}).proved, "a finite feasible improvement does not prove unboundedness");
    Fixture curve("II", {"E 0 2 1 1 0 2 -1 1 1 1"}, {{1}}, "0 1 1 1 1 1", {2,4});
    check(!trajectory(curve, {1,1}).proved, "a nonlinear residual is not an affine ray certificate");
    Fixture disequality("I", {"E 0 1 1 1 0 1"}, {{-1}}, "0 1 1 1 0 1", {1}, "min");
    check(!trajectory(disequality, {2}).proved, "a direction that would cross a disequality is rejected");
    Fixture infeasible("I", {"L 0 1 1 1 0 1"}, {{1}}, "0 1 1 1 0 1", {2});
    check(!trajectory(infeasible, {0}).proved, "an infeasible current base cannot produce a certificate");
    check(!trajectory(branch, {2,1}).proved, "identical points provide no improving direction");
    check(!trajectory(branch, {}).proved, "an incomplete previous assignment provides no direction");
    check(trajectory(branch, {0,-1}, 0).status == "budget", "expired trajectory probes report the budget miss");

    __int128_t first, last;
    if (nia::parse_omt_integer("-170141183460469231731687303715884105728", first) &&
        nia::parse_omt_integer("170141183460469231731687303715884105727", last)) {
        Fixture wide("II", {}, {}, "0 1 1 1 0 1", {last,1});
        auto big = trajectory(wide, {first,0});
        check(big.proved && array(big.certificate_json, "direction") ==
              std::vector<std::string>{"340282366920938463463374607431768211455","1"},
              "the integer difference is computed before any signed 128-bit overflow");
    } else check(false, "signed 128-bit boundaries parse for trajectory test");
}
void mixed_trajectory() {
    Fixture increasing("II", {"L -2 1 1 1 0 1", "E 0 1 1 1 1 1"}, {{1,2}},
                       "0 1 1 1 0 1", {2,0});
    const Values older{0,-1}, previous{1,1};
    check(!nia::prove_omt_trajectory_ray(increasing.s, previous, increasing.base, 1).proved,
          "the adjacent direction violates the improving branch");
    check(!nia::prove_omt_trajectory_ray(increasing.s, older, increasing.base, 1).proved,
          "the direction from the older point also violates the improving branch");
    auto result = nia::prove_omt_mixed_trajectory_ray(increasing.s, older, previous, increasing.base, 1);
    check(result.proved && result.direction_backend == "mixed_trajectory" && result.queries == 0,
          "mixing weight one half creates a ray along the unbounded branch");
    if (result.proved) validate_certificate(increasing.s, increasing.base, result);
    check(array(result.certificate_json, "direction") == std::vector<std::string>{"1","0"},
          "the rational weight yields primitive integer direction (1,0)");

    Fixture decreasing("II", {"L -2 1 -1 1 0 1", "E 0 1 1 1 1 1"}, {{1,2}},
                       "0 1 1 1 0 1", {-2,0}, "min");
    auto minimum = nia::prove_omt_mixed_trajectory_ray(decreasing.s, {0,-1}, {-1,1}, decreasing.base, 1);
    check(minimum.proved && field(minimum.certificate_json, "objective_slope") == "-1",
          "minimization admits an exactly decreasing objective");
    if (minimum.proved) validate_certificate(decreasing.s, decreasing.base, minimum);

    Fixture capped("II", {"L -2 1 1 1 0 1"}, {{1}}, "0 1 1 1 0 1", {2,0});
    check(!nia::prove_omt_mixed_trajectory_ray(capped.s, older, previous, capped.base, 1).proved,
          "the strict improvement test rules out every direction under a hard cap");

    Fixture product("II", {"L -2 1 1 1 0 1", "E 0 1 1 2 0 1 1 1"}, {{1,2}},
                    "0 1 1 1 0 1", {2,0});
    auto cancellation = nia::prove_omt_mixed_trajectory_ray(product.s, older, previous, product.base, 1);
    check(cancellation.proved && array(cancellation.certificate_json, "fixed") == std::vector<std::string>{"1"},
          "the exact cancellation weight fixes y so the product equality stays true");
    if (cancellation.proved) validate_certificate(product.s, product.base, cancellation);
    check(nia::prove_omt_mixed_trajectory_ray(increasing.s, older, previous, increasing.base, 0).status=="budget",
          "a mixed ray cannot be issued after the proof budget");
}
void polynomial_trajectory() {
    auto probe = [](const Fixture& fixture, const Values& previous, bool expected,
                    const std::string& name, double seconds = 1.0) {
        const auto rng = fixture.s.mt;
        const auto solution = fixture.s._solution;
        auto result = nia::prove_omt_polynomial_trajectory_ray(fixture.s, previous, fixture.base, seconds);
        check(result.proved == expected, name + ": got " + result.status);
        check(result.direction_backend == "polynomial_trajectory" && result.queries == 0,
              "polynomial trajectory checks exact substitutions without a direction query");
        check(fixture.s.mt == rng && fixture.s._solution == solution, "polynomial trajectory preserves solver state");
        check(result.proved ? result.status == "proved" : result.certificate_json == "null",
              "only a successful polynomial trajectory emits a certificate");
        return result;
    };

    const std::string curve = "E 0 2 1 1 0 2 1 1 1 1"; // z = -x^2
    Fixture parabola("II", {curve}, {{1}}, "0 1 1 1 1 1", {2,-4}, "min");
    auto ray = probe(parabola, {1,-1}, true, "z = -x^2 is unbounded below");
    check(ray.certificate_json ==
          "{\"kind\":\"polynomial_ray\",\"version\":1,\"base\":[\"2\",\"-4\"],"
          "\"coordinates\":[[\"2\",\"1\"],[\"-4\",\"-4\",\"-1\"]],\"start\":\"0\","
          "\"literals\":[1],\"objective_polynomial\":[\"-4\",\"-4\",\"-1\"]}",
          "the certificate gives the exact parabola coefficients in native variable order");

    Fixture tail("IIB", {curve, "L -2 1 1 1 0 1", "L 100 1 -1 1 0 2",
                         "L 100 1 -1 1 0 2", "B 2"}, {{1},{2,4,3},{-5}},
                 "0 1 1 1 1 1", {2,-4,-1}, "min");
    auto eventual = probe(tail, {1,-1,-1}, true, "a different hard disjunct can hold on the polynomial tail");
    check(field(eventual.certificate_json, "start") == "101" &&
          array(eventual.certificate_json, "literals") == std::vector<std::string>{"-5","1","4"},
          "equal eventual cutoffs use native clause order and retain signed Boolean witnesses");
    check(eventual.certificate_json.find("[\"-4\",\"-4\",\"-1\"],[\"-1\"]]") != std::string::npos,
          "the Boolean coordinate stays at the base branch value");
    check(probe(tail, {1,-1,-1}, true, "replayed polynomial trajectory proves").certificate_json ==
          eventual.certificate_json, "the same trajectory emits a deterministic certificate");

    Fixture capped("II", {curve, "L -2 1 1 1 0 1"}, {{1},{2}}, "0 1 1 1 1 1", {2,-4}, "min");
    probe(capped, {1,-1}, false, "a hard cap rules out the improving polynomial trajectory");
    Fixture bad_anchor("II", {curve, "L 0 1 1 1 0 1", "L 3 1 -1 1 0 1"}, {{1},{2,3}},
                       "0 1 1 1 1 1", {2,-4}, "min");
    probe(bad_anchor, {-1,-1}, false, "the supplied base must satisfy every hard clause");
    Fixture bad_previous("II", {curve, "L 2 1 -1 1 0 1"}, {{1},{2}}, "0 1 1 1 1 1", {2,-4}, "min");
    probe(bad_previous, {1,-1}, false, "both trajectory points must satisfy the hard formula");
    Fixture regresses("I", {}, {}, "0 1 1 1 0 2", {-2});
    probe(regresses, {-3}, false, "the base objective must strictly improve on the previous objective");
    Fixture turns("I", {}, {}, "0 1 1 1 0 2", {-1}, "min");
    probe(turns, {-2}, false, "an initially improving quadratic objective still needs an improving leading sign");

    Fixture chained("III", {"E 0 2 1 1 1 2 -1 1 2 1", curve}, {{1},{2}},
                    "0 1 1 1 2 1", {4,-16,256});
    auto chain = probe(chained, {2,-4,16}, true, "reverse-ordered acyclic definitions are lifted with primitive free differences");
    check(chain.certificate_json.find("\"coordinates\":[[\"4\",\"1\"],[\"-16\",\"-8\",\"-1\"],"
                                      "[\"256\",\"256\",\"96\",\"16\",\"1\"]]") != std::string::npos,
          "the derived fourth degree coordinate and primitive free slope are exact");

    Fixture cyclic("II", {"E 0 2 1 1 1 1 -1 1 0 2", "E 0 2 1 1 0 1 -1 1 1 2"}, {{1},{2}},
                   "0 1 1 1 0 1", {1,1});
    probe(cyclic, {0,0}, false, "a cyclic pair of definitions is declined");
    Fixture high_degree("II", {"E 0 2 1 1 1 1 -1 1 0 33"}, {{1}}, "0 1 1 1 1 1", {1,1});
    probe(high_degree, {0,0}, false, "polynomial degree above the resource limit is declined");
    Fixture high_coefficient("II", {}, {}, "0 1 1 2 0 1 1 4000", {2,3});
    probe(high_coefficient, {1,3}, false, "polynomial coefficients above the resource limit are declined");
    Fixture zero("II", {"E 0 1 1 1 1 1", "E 0 1 1 2 0 1000 1 1"}, {{1},{2}}, "0 1 1 1 0 2", {2,0});
    auto zero_factor = probe(zero, {1,0}, true, "an identically zero factor removes an otherwise high degree monomial");
    check(zero_factor.certificate_json.find("\"coordinates\":[[\"2\",\"1\"],[]]") != std::string::npos,
          "an identically zero coordinate uses the empty polynomial encoding");
    Fixture disequality("I", {"E 0 1 1 1 0 1", "L 2 1 1 1 0 1"}, {{-1},{-2}}, "0 1 1 1 0 1", {1}, "min");
    probe(disequality, {2}, false, "a negated inequality that fails eventually also caps a polynomial ray");
    Fixture crossing("I", {"E 0 1 1 1 0 1"}, {{-1}}, "0 1 1 1 0 1", {1}, "min");
    auto after_root = probe(crossing, {2}, true, "a disequality can regain truth after a finite root");
    check(field(after_root.certificate_json, "start") == "2", "strict dominance excludes the integer root itself");
    check(probe(parabola, {1,-1}, false, "an exhausted polynomial probe stops", 0).status == "budget",
          "zero allotted time reports a budget miss");
}

void step_domain_ray() {
    Fixture gap("I", {"L 0 1 -1 1 0 1", "L 10 1 1 1 0 1"}, {{1,2}},
                "0 1 1 1 0 1", {0}, "min");
    const auto original_rng = gap.s.mt;
    const auto ray = nia::prove_omt_step_domain_ray(gap.s, gap.base, 1.0);
    check(ray.proved && ray.queries == 0 && ray.direction_backend == "step_domain_ray",
          "a single accepted model yields an unbounded integer step tail");
    check(field(ray.certificate_json, "kind") == "polynomial_ray" &&
          field(ray.certificate_json, "start") == "11" &&
          array(ray.certificate_json, "literals") == std::vector<std::string>{"2"} &&
          array(ray.certificate_json, "objective_polynomial") == std::vector<std::string>{"0","-1"},
          "the certificate crosses a gap using a tail disjunct that is false at the base");
    check(gap.s.mt == original_rng, "the step proof does not change the search random state");

    Fixture square("I", {"L 0 1 -1 1 0 1"}, {{1}}, "0 1 1 1 0 2", {0});
    const auto quadratic = nia::prove_omt_step_domain_ray(square.s, square.base, 1.0);
    check(quadratic.proved &&
          array(quadratic.certificate_json, "objective_polynomial") == std::vector<std::string>{"0","0","1"},
          "positive quadratic growth proves unbounded maximization");
    check(!nia::prove_omt_step_domain_ray(square.s, Values{-1}, 1.0).proved,
          "a true tail requires an independently feasible native base");
    Fixture bounded("I", {"L 0 1 -1 1 0 1"}, {{1}}, "0 1 1 1 0 1", {0}, "min");
    check(!nia::prove_omt_step_domain_ray(bounded.s, bounded.base, 1.0).proved,
          "the improving half line is rejected by a hard lower bound");
    check(nia::prove_omt_step_domain_ray(gap.s, gap.base, 0.0).status == "budget",
          "no tail proof can run after the proof allowance");

    const std::vector<std::vector<int>> repeated_clauses(20000, {1});
    Fixture large("I", {"L 0 1 -1 1 0 1"}, repeated_clauses, "0 1 1 1 0 1", {0});
    check(large.s._clauses.size() == repeated_clauses.size() &&
          nia::prove_omt_step_domain_ray(large.s, large.base, 1.0).proved,
          "the proof work allowance covers a large hard formula with shared literals");
}

void objective_axis_projection() {
    // Maximizing x. At x=0 the arithmetic branch is impossible. The
    // projection must discover y>0 and the branch, then move to a finite base.
    const Fixture unbounded("IIB", {"L 25 1 -1 2 0 1 1 1", "L 1 1 -1 1 1 1", "B 2"},
                            {{1, -3}, {2, -3}, {3}}, "0 1 1 1 0 1", {0, 0, -1});
    const auto rng=unbounded.s.mt;
    const auto found=nia::prove_omt_axis_projection(unbounded.s, 1.0);
    check(found.proof.proved&&found.proof.direction_backend=="axis_projection", "projection can synthesize a ray before any feasible incumbent");
    if(found.proof.proved){
        check(found.base.size()==3&&found.base[0]>0&&found.base[1]>0&&found.base[2]==1,
              "projection rebases the exact integer cutoff and preserves the required Boolean branch");
        validate_certificate(unbounded.s,found.base,found.proof);
    }
    check(unbounded.s.mt==rng,"the private projected search preserves the ordinary search random stream");

    // Minimize -x while x must eventually be strictly positive and nonzero.
    const Fixture signed_branch("I", {"L 0 1 1 1 0 1", "E -2 1 1 1 0 1"}, {{-1}, {-2}},
                                "0 1 -1 1 0 1", {0}, "min");
    const auto signed_result=nia::prove_omt_axis_projection(signed_branch.s, 1.0);
    check(signed_result.proof.proved&&signed_result.base.front()>=3,
          "negative objective coefficient, strict signed inequalities and disequality use the improving tail");
    if(signed_result.proof.proved)validate_certificate(signed_branch.s,signed_result.base,signed_result.proof);

    const Fixture finite("I", {"L -10 1 1 1 0 1"}, {{1}}, "0 1 1 1 0 1", {0});
    check(!nia::prove_omt_axis_projection(finite.s, 1.0).proof.proved, "the upper bound rules out the increasing ray");
    check(nia::prove_omt_axis_projection(unbounded.s, 0).proof.status=="budget", "expired projection cannot publish a certificate");
}

void polynomial_arc_moves() {
    // x starts at 0 and is restricted to [0,2] or [20,100]. The
    // dependent coordinate y=x*x sets a tighter bound on x.
    const Fixture bounded("II", {"E 0 2 1 1 0 2 -1 1 1 1", "L 0 1 -1 1 0 1",
        "L -2 1 1 1 0 1", "L 20 1 -1 1 0 1", "L -100 1 1 1 0 1", "L -1600 1 1 1 1 1"},
        {{1}, {2}, {3,4}, {5}, {6}}, "0 1 1 1 1 1", {0,0});
    const Values lo{0,0}, hi{100,1600};
    const auto proposals = nia::omt_polynomial_arc_moves(bounded.s, bounded.base, lo, hi, 1.0);
    check(!proposals.empty(), "a nonlinear equality admits a joint improvement from the initial point");
    for (size_t i = 0; i < proposals.size(); ++i) {
        auto point = bounded.base;
        for (const auto& [v, value] : proposals[i]) point.at(v) = value;
        const std::vector<mpz_class> exact_point{exact(point[0]), exact(point[1])};
        for (const auto& c : bounded.s._clauses) {
            const auto satisfies = [&](int id) { return truth(bounded.s, id, exact_point); };
            check(std::any_of(c.literals.begin(), c.literals.end(), satisfies), "every curved move satisfies all clauses");
        }
        check(point[1] > 0, "every curved move strictly improves the objective");
        if (i == 0) check(point == Values{40,1600}, "choose the tightest finite endpoint across the disjunction");
    }
    check(nia::omt_polynomial_arc_moves(bounded.s, bounded.base, lo, hi, 0).empty(), "an expired arc probe publishes nothing");
    check(nia::omt_polynomial_arc_moves(bounded.s, Values{40,1600}, lo, hi, 1.0).empty(), "a finite plateau gives no improving arc candidate");

    // 100*y=x*x and 2*z=y force x to be a multiple of 20. The
    // second equality must rescale the arc already built for the first.
    const Fixture congruent("III", {"E 0 2 1 1 0 2 -100 1 1 1", "E 0 2 1 1 1 1 -2 1 2 1",
        "L 0 1 -1 1 0 1", "L -70 1 1 1 0 1"}, {{1},{2},{3},{4}}, "0 1 1 1 2 1", {0,0,0});
    const auto integral = nia::omt_polynomial_arc_moves(congruent.s, congruent.base,
                                                        Values{0,0,0}, Values{70,49,25}, 1.0);
    check(!integral.empty(), "arc search can satisfy two coupled divisibility conditions");
    if (!integral.empty()) {
        auto point = congruent.base;
        for (const auto& [v, value] : integral.front()) point.at(v) = value;
        check(point == Values{60,36,18}, "the quadratic and linear congruences retain the best reachable endpoint");
    }

    // a=b and a=-b can create a cycle in the greedy definition graph. They
    // stay hard constraints, while the independent arc y=x*x can still move.
    const Fixture cycle("IIII", {"E 0 2 1 1 0 1 -1 1 1 1", "E 0 2 1 1 0 1 1 1 1 1",
        "E 0 2 1 1 2 2 -1 1 3 1", "L 0 1 -1 1 2 1", "L -7 1 1 1 2 1"},
        {{1},{2},{3},{4},{5}}, "0 1 1 1 3 1", {0,0,0,0});
    const auto across_cycle = nia::omt_polynomial_arc_moves(cycle.s, cycle.base,
                                                            Values{-1,-1,0,0}, Values{1,1,7,49}, 1.0);
    check(!across_cycle.empty(), "an unrelated cycle does not disable the polynomial arc");
    if (!across_cycle.empty()) {
        auto point = cycle.base;
        for (const auto& [v, value] : across_cycle.front()) point.at(v) = value;
        check(point == Values{0,0,7,49}, "both dropped and selected definitions remain hard constraints");
    }
}

void booleans_and_declines() {
    Fixture branch("IB", {"B 1", "L 0 1 1 1 0 1"}, {{1,2}}, "0 1 1 1 0 1", {0,1});
    branch.run(true, "true Boolean branch admits an objective ray");
    Fixture blocked("IB", {"B 1", "L 0 1 1 1 0 1"}, {{1,2}}, "0 1 1 1 0 1", {0,-1});
    blocked.run(false, "fixed false Boolean retains the bounded arithmetic branch");
    __int128_t huge; check(nia::parse_omt_integer("1298074214633706907132624082305024", huge), "large bounded base parses");
    Fixture finite("I", {"L -1298074214633706907132624082305024 1 1 1 0 1"}, {{1}}, "0 1 1 1 0 1", {huge});
    finite.run(false, "large feasible objective does not prove actual unboundedness");
    Fixture curve("II", {"E 0 2 1 1 0 2 -1 1 1 1"}, {{1}}, "0 1 1 1 1 1", {1,1});
    curve.run(false, "unbounded curved feasible set has no supported affine ray");
    Fixture omitted("II", {"E 0 2 1 2 0 1 1 1 -1 1 0 1", "L -3 1 1 1 1 1", "L 3 1 -1 1 1 1"}, {{1},{2},{3}}, "0 1 1 1 0 1", {0,3});
    omitted.run(false, "all selected conjuncts remain enforced after fixing nonlinear factors");
    Fixture infeasible("I", {"L 0 1 1 1 0 1"}, {{1}}, "0 1 1 1 0 1", {1});
    infeasible.run(false, "infeasible supplied base cannot yield a proof");
    auto empty = nia::prove_omt_unbounded(branch.s, branch.base, 0);
    check(!empty.proved && empty.queries == 0 && empty.status == "budget", "zero proof budget makes no query");
    auto nan = nia::prove_omt_unbounded(branch.s, branch.base, std::numeric_limits<double>::quiet_NaN());
    check(!nan.proved && nan.queries == 0, "NaN proof budget cannot trigger work");
    auto tiny = nia::prove_omt_unbounded(branch.s, branch.base, 1e-300);
    check(!tiny.proved && tiny.queries == 0 && tiny.status == "budget", "tiny positive budget expires before direction search");
    auto bad_boolean = nia::prove_omt_unbounded(branch.s, Values{0,0}, 1);
    check(!bad_boolean.proved && bad_boolean.queries == 0, "Boolean base must be encoded as plus or minus one");
    auto padded = nia::prove_omt_unbounded(branch.s, Values{0,1,99,99}, 1);
    check(padded.proved && array(padded.certificate_json, "base").size() == 2, "native assignment padding never becomes phantom certificate variables");
    Fixture empty_clause("I", {}, {{}}, "0 1 1 1 0 1", {0});
    empty_clause.run(false, "empty native hard clause prevents every proof");
    auto missing = nia::prove_omt_unbounded(branch.s, Values{}, 1);
    check(!missing.proved && missing.queries == 0, "incomplete base is rejected before direction search");
}
}
int main() {
    linear_and_signed(); nonlinear_and_exact(); search_guided_fixed_sets(); exact_substitution_and_selection();
    incumbent_trajectory(); projected_trajectory(); mask_trajectory(); mixed_trajectory(); polynomial_trajectory(); step_domain_ray();
    objective_axis_projection(); polynomial_arc_moves(); booleans_and_declines();
    if (failures) { std::cerr << failures << " unbounded ray checks failed\n"; return 1; }
    std::cout << "native unbounded ray semantic checks passed\n";
}
