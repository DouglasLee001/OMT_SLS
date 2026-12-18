/* Initial activity hints scoped to one embedded source-level check. */
#pragma once

#include <algorithm>
#include <cmath>
#include <map>
#include <string>
#include <utility>

class expr;

namespace smt {

class context;

// The Boolean key is true for an integer constant and false for a Boolean.
using source_activity_weights = std::map<std::pair<std::string, bool>, double>;

struct source_activity_statistics {
    unsigned searches = 0;
    unsigned promoted = 0;
    unsigned newly_promoted = 0;
};

class scoped_source_activity {
    inline static thread_local scoped_source_activity const* active = nullptr;
    scoped_source_activity const* previous;

    static double maximum_weight(source_activity_weights const& weights) {
        double maximum = 0;
        for (auto const& entry : weights)
            if (std::isfinite(entry.second))
                maximum = std::max(maximum, entry.second);
        return maximum;
    }

public:
    source_activity_weights const& weights;
    source_activity_statistics& statistics;
    double const maximum;
    bool const guide_new_atoms;
    mutable unsigned new_atom_visits = 32768;

    scoped_source_activity(source_activity_weights const& weights, source_activity_statistics& statistics,
                           bool guide_new_atoms = false)
        : previous(active), weights(weights), statistics(statistics),
          maximum(maximum_weight(weights)), guide_new_atoms(guide_new_atoms) {
        active = maximum > 0 ? this : nullptr;
    }
    ~scoped_source_activity() { active = previous; }

    scoped_source_activity(scoped_source_activity const&) = delete;
    scoped_source_activity& operator=(scoped_source_activity const&) = delete;

    static scoped_source_activity const* current() { return active; }
    static bool guides_new_atoms() { return active && active->guide_new_atoms && active->new_atom_visits; }
};

double source_activity_at_creation(context&, expr const* atom, double current_activity);

}
