"""Search for an affine integer ray through or near a verified native model.

For fixed x and d a trial update changes one coordinate by k*t**r.  All
coefficients of the resulting polynomial in t are integer polynomials in k.
The first nonzero coefficient, in descending order, decides eventual truth.
The search is incomplete. Only an independently checked witness is accepted.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
import json
from math import comb, isfinite
from pathlib import Path
import random
import sys
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "script"))
from verify_optimize import evaluate_model, parse_native, verify_unbounded_certificate

MODES = ("slope", "shift", "slope-grid", "shift-grid")


def trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)


def evaluate(p, x):
    value = 0
    for a in reversed(p):
        value = value * x + a
    return value


def merge(intervals):
    result = []
    for a, b in sorted(intervals):
        if a > b:
            continue
        if result and a <= result[-1][1] + 1:
            result[-1] = result[-1][0], max(b, result[-1][1])
        else:
            result.append((a, b))
    return result


def intersect(left, right):
    return merge((max(a, c), min(b, d)) for a, b in left for c, d in right)


def complement(points, lo, hi):
    result = []
    for a, b in points:
        if lo < a:
            result.append((lo, a - 1))
        lo = b + 1
    if lo <= hi:
        result.append((lo, hi))
    return result


@lru_cache(maxsize=8192)
def nonpositive(p, lo, hi):
    """Integer intervals where p <= 0. Split at sign changes of the forward difference."""
    if lo > hi:
        return []
    if len(p) == 1 or lo == hi:
        return [(lo, hi)] if evaluate(p, lo) <= 0 else []
    if p[-1] == 0:
        return nonpositive(trim(list(p)), lo, hi)
    if len(p) == 2:
        a, b = p
        if b > 0:
            return merge([(lo, min(hi, -a // b))])
        return merge([(max(lo, -(a // b)), hi)])
    delta = tuple(sum(comb(i, j) * p[i] for i in range(j + 1, len(p)))
                  for j in range(len(p) - 1))
    falling = nonpositive(delta, lo, hi - 1)
    result = []
    for start, end in falling + complement(falling, lo, hi - 1):
        # A difference over [start, end] concerns points through end + 1.
        stop = end + 1
        inside = evaluate(p, start) <= 0
        if inside == (evaluate(p, stop) <= 0):
            if inside:
                result.append((start, stop))
            continue
        a, b = start, stop
        while b - a > 1:
            mid = (a + b) // 2
            if (evaluate(p, mid) <= 0) == inside:
                a = mid
            else:
                b = mid
        result.append((start, a) if inside else (b, stop))
    return merge(result)


def representative_radius(poly):
    """Include an integer strictly past the Cauchy bound of every nonconstant row."""
    radius = 2
    for row in poly:
        p = trim(list(row))
        if len(p) > 1:
            radius = max(radius, 2 + max(map(abs, p[:-1])) // abs(p[-1]))
    return radius


def tail_valid(p, kind):
    # D is a normalized minimization objective. Its constant term cannot imply divergence.
    active = p[1:] if kind == "D" else p
    leading = next((a for a in reversed(active) if a), 0)
    return {"E": leading == 0, "L": leading <= 0, "D": leading < 0}[kind]


@lru_cache(maxsize=16384)
def coefficient_domain(poly, kind, positive, radius):
    """Return all satisfying k within the representative window, including isolated roots."""
    pending = [(-radius, radius)]
    valid = []
    for row in reversed(poly[1:] if kind == "D" else poly):
        if not pending:
            break
        p = trim(list(row))
        if p == (0,):
            continue
        le = nonpositive(p, -radius, radius)
        ge = nonpositive(tuple(-a for a in p), -radius, radius)
        if kind != "E":
            valid.extend(intersect(pending, complement(ge, -radius, radius)))
        pending = intersect(pending, intersect(le, ge))
    if kind != "D":
        valid.extend(pending)
    valid = merge(valid)
    return valid if positive else complement(valid, -radius, radius)


def support(expr):
    return {v for scale, factors in expr[1] for v, exponent in factors if scale and exponent}


def parameterize(expr, x, d, v, r):
    """Expand P(x + t*d + k*t**r*e_v), indexed first by degree in t and then in k."""
    constant, terms = expr
    coefficients = defaultdict(int)
    coefficients[0, 0] = constant
    for scale, factors in terms:
        active = []
        for j, power in factors:
            if j != v and not d[j]:
                scale *= x[j]**power
                if not scale:
                    break
            else:
                active.append((j, power))
        if not scale:
            continue
        if sum(p for _, p in active) > 16:
            raise OverflowError("unsupported active degree")
        partial = {(0, 0): scale}
        for j, power in active:
            for _ in range(power):
                out = defaultdict(int)
                for (a, b), z in partial.items():
                    if not z:
                        continue
                    if x[j]:
                        out[a, b] += x[j] * z
                    if d[j]:
                        out[a + 1, b] += d[j] * z
                    if j == v:
                        out[a + r, b + 1] += z
                partial = out
        for degree, coefficient in partial.items():
            coefficients[degree] += coefficient
    rows = [[0] for _ in range(1 + max(i for i, _ in coefficients))]
    for (i, j), z in coefficients.items():
        if not z:
            continue
        if j >= len(rows[i]):
            rows[i].extend([0] * (j + 1 - len(rows[i])))
        rows[i][j] = z
    return tuple(trim(row) for row in rows)


def expand(poly, k):
    return trim([evaluate(row, k) for row in poly])


def along(expr, x, d):
    return expand(parameterize(expr, x, d, -1, 0), 0)


def translate(p, h):
    return trim([sum(comb(i, j) * p[i] * h**(i-j) for i in range(j, len(p)))
                 for j in range(len(p))])


def threshold(p):
    return 1 if p == (0,) else 1 + sum(map(abs, p[:-1])) // abs(p[-1])


def canonical(p):
    return [] if p == (0,) else list(map(str, p))


def check_certificate(query, anchor, x, d):
    """Reread every clause, choose permanent witnesses, and validate translated coordinates."""
    atoms = {}
    for j, (kind, e) in query["literals"].items():
        if kind == "B":
            atoms[j] = x[e] == 1, (0,)
        else:
            p = along(e, x, d)
            atoms[j] = tail_valid(p, kind), p
    chosen = set()
    for clause in query["clauses"]:
        usable = [l for l in clause if atoms[abs(l)][0] == (l > 0)]
        if not usable:
            raise ValueError("clause without a permanent witness")
        chosen.add(min(usable, key=lambda l: threshold(atoms[abs(l)][1])))
    goal = along(query["objective"], x, d)
    ref = along(query["objective"], anchor, [0] * len(anchor))[0]
    if len(goal) < 2 or (goal[-1] > 0) != (query["direction"] == "max"):
        raise ValueError("incorrect objective direction")

    # After a constant shift the new intercept may be infeasible. Start the
    # certificate in the proven tail, strictly improving the original value.
    h = 0
    if x != anchor:
        improvement = (goal[0] - ref,) + goal[1:]
        h = max([threshold(improvement)] + [threshold(atoms[abs(l)][1]) for l in chosen])
    points = [trim([b + s*h, s]) for b, s in zip(x, d)]
    bound = max([1] + [threshold(translate(atoms[abs(l)][1], h)) for l in chosen])
    certificate = dict(kind="polynomial_ray", version=1,
                       base=[str(p[0]) for p in points], coordinates=[canonical(p) for p in points],
                       objective_polynomial=canonical(translate(goal, h)),
                       start=str(bound), literals=sorted(chosen))
    base = verify_unbounded_certificate(query, certificate)
    if h and not (base < ref if query["direction"] == "min" else base > ref):
        raise ValueError("shifted origin fails to improve the incumbent")
    return certificate

class Search:
    """Weighted local repair on the eventual truth of the original clauses."""

    def __init__(self, query, anchor, mode, seed=0):
        if mode not in MODES:
            raise ValueError(mode)
        self.query = query
        self.anchor = anchor
        self.mode = mode
        self.rng = random.Random(seed)
        self.terms = dict(query["literals"])
        # Native literal IDs start at 1. ID 0 denotes the divergence requirement.
        self.terms[0] = ("D", query["objective"])
        self.clauses = query["clauses"] + [[0]]
        self.goal = len(query["clauses"])
        self.targets = {}
        self.members = defaultdict(list)
        self.uses = {j: ({e} if k == "B" else support(e)) for j, (k, e) in self.terms.items()}
        for cid, clause in enumerate(self.clauses):
            keys = set().union(*(self.uses[abs(l)] for l in clause))
            self.targets[cid] = sorted(keys)
            for j in keys:
                self.members[j].append(cid)

    def polynomial(self, literal, v=-1, r=0):
        kind, e = self.terms[abs(literal)]
        if kind == "B":
            # Boolean values are represented by -1 and 1. Only flips are allowed.
            return ((-self.x[e], -1) if v == e else (-self.x[e],),)
        p = parameterize(e, self.x, self.d, v, r)
        if kind == "D" and self.query["direction"] == "max":
            return tuple(tuple(-z for z in row) for row in p)
        return p

    def true(self, literal):
        kind, e = self.terms[abs(literal)]
        if kind == "B":
            return (self.x[e] == 1) == (literal > 0)
        return tail_valid(expand(self.polynomial(literal), 0), kind) == (literal >= 0)

    def domains(self, v, r):
        """Skip clauses already satisfied by a literal that the proposed update cannot affect."""
        radius = 2
        active = {}
        for c in self.members[v]:
            if monotonic() > self.end:
                raise TimeoutError()
            if any(v not in self.uses[abs(l)] and self.true(l) for l in self.clauses[c]):
                continue
            terms = []
            for literal in self.clauses[c]:
                if v not in self.uses[abs(literal)]:
                    continue
                p = self.polynomial(literal, v, r)
                kind = self.terms[abs(literal)][0]
                terms.append((p, "L" if kind == "B" else kind, literal >= 0))
                radius = max(radius, representative_radius(p))
            active[c] = terms
        domains = {c: merge(pair for p, kind, pos in terms
                            for pair in coefficient_domain(p, kind, pos, radius))
                   for c, terms in active.items()}
        return domains, radius

    def choices(self, clause, v, r):
        boolean = self.query["variables"][v][0] == "B"
        if boolean and r:
            return
        domains, radius = self.domains(v, r)
        if not domains.get(clause):
            return
        if self.mode.endswith("-grid") and not boolean:
            old = self.d[v] if r else self.x[v] - self.anchor[v]
            grid = {j * (1 << k) for j in (-1, 1) for k in range(min(129, radius.bit_length() + 1))}
            if old:
                grid.add(-old)
            if self.x[v]:
                grid.update((-self.x[v], self.x[v]))
            for k in sorted(grid):
                if not any(a <= k <= b for a, b in domains[clause]):
                    continue
                gain = sum(self.weights[i] * (int(any(a <= k <= b for a, b in spans))
                                              - int(i not in self.bad))
                           for i, spans in domains.items())
                yield gain, r, -abs(k), self.rng.random(), v, k
            return

        # Clause truth is constant between consecutive endpoints. Scan these
        # cells, splitting at zero to avoid proposing the current coefficient.
        weights = defaultdict(int)
        for edge in (-radius, radius + 1, 0, 1):
            weights[edge] = 0
        current = 0
        for i, spans in domains.items():
            weight = self.weights[i]
            if i not in self.bad:
                current += weight
            for a, b in spans:
                weights[a] += weight
                weights[b + 1] -= weight
        score = 0
        edges = sorted(weights)
        for a, z in zip(edges, edges[1:]):
            score += weights[a]
            if a == 0:
                continue
            k = -2 * self.x[v] if boolean else (a if a > 0 else z - 1)
            if not a <= k < z or not any(i <= k <= j for i, j in domains[clause]):
                continue
            if abs(k).bit_length() <= 256:
                yield score - current, r, -abs(k), self.rng.random(), v, k

    def move(self, clause, last):
        targets = self.targets[clause].copy()
        self.rng.shuffle(targets)
        modes = (1,) if self.mode.startswith("slope") else (1, 0)
        choices = [item for v in targets[:24] for r in modes for item in self.choices(clause, v, r)]
        if not choices:
            # For a product at zero it can take two edits before a strict
            # improvement is visible in any one-dimensional domain.
            sides = [v for v in targets if self.query["variables"][v][0] == "I"]
            if not sides:
                return None
            v = self.rng.choice(sides)
            r = 1 if len(modes) == 1 else self.rng.randrange(2)
            return v, r, self.rng.choice([-1, 1])

        candidates = [p for p in choices if (p[4], p[1], p[5]) != last] or choices
        gain, r, _, _, v, k = max(candidates)
        if gain <= 0:
            for j in self.bad:
                if j != self.goal:
                    self.weights[j] += 1
            if self.rng.random() < .2:
                _, r, _, _, v, k = self.rng.choice(candidates)
        return v, r, k

    def solve(self, seconds, steps):
        if not self.uses[0]:
            return None
        self.end = monotonic() + seconds
        self.weights = [1] * self.goal + [12]
        self.x = self.anchor.copy()
        self.d = [0] * len(self.x)
        self.bad = {self.goal}
        last = None
        try:
            for _ in range(steps):
                if monotonic() >= self.end:
                    return None
                clause = self.goal if self.goal in self.bad else self.rng.choice(sorted(self.bad))
                change = self.move(clause, last)
                if change is None:
                    return None
                v, r, k = change
                (self.d if r else self.x)[v] += k
                last = v, r, -k
                for j in self.members[v]:
                    if any(self.true(l) for l in self.clauses[j]):
                        self.bad.discard(j)
                    else:
                        self.bad.add(j)
                if not self.bad:
                    cert = check_certificate(self.query, self.anchor, self.x, self.d)
                    return cert if monotonic() < self.end else None
        except (OverflowError, TimeoutError):
            return None
        return None


def propose(query, model_text, mode="shift", seconds=2, steps=256, seed=0):
    """Validate the input model, then return a checked native certificate or None."""
    if not isfinite(seconds) or seconds < 0 or steps < 0:
        raise ValueError("invalid search budget")
    evaluate_model(query, model_text)
    values = dict(line.rsplit("\t", 1) for line in model_text.splitlines())
    anchor = [int(values[name]) if ty == "I" else (1 if values[name] == "true" else -1)
              for _, (ty, name) in sorted(query["variables"].items())]
    deadline = monotonic() + seconds
    engine = Search(query, anchor, mode, seed)
    return engine.solve(max(0, deadline - monotonic()), steps)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("model", type=Path)
    parser.add_argument("--mode", choices=MODES, default="shift")
    parser.add_argument("--seconds", type=float, default=2)
    parser.add_argument("--steps", type=int, default=256)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    cert = propose(parse_native(args.native.read_text()), args.model.read_text(),
                   args.mode, args.seconds, args.steps, args.seed)
    print(json.dumps({"status": "native_unbounded" if cert else "unknown", "certificate": cert}))


if __name__ == "__main__":
    main()

