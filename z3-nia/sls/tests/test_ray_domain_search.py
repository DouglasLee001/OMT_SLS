"""Exact direction-domain search on small, deterministic native formulas."""
import random
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "experiment"))
sys.path.insert(0, str(ROOT.parent / "script"))

from ray_domain_search import (
    Search, coefficient_domain, evaluate, expand, parameterize, propose,
    representative_radius, tail_valid,
)
from verify_optimize import verify_unbounded_certificate, VerificationError


def formula(literals, clauses, n, *, boolean=False, objective=None, direction="max"):
    return {
        "status": "ready",
        "variables": {i: ("B" if boolean and i == n - 1 else "I", f"x{i}") for i in range(n)},
        "literals": dict(enumerate(literals, 1)),
        "clauses": clauses,
        "direction": direction,
        "objective": objective or (0, [(1, [(0, 1)])]),
    }


class TestDomains(unittest.TestCase):
    def test_leading_cancellation(self):
        # (k^2-4)t^2 - kt <= 0 holds eventually at k=2 but fails at k=-2.
        p = ((0,), (0, -1), (-4, 0, 1))
        self.assertEqual(coefficient_domain(p, "L", True, 10), [(-1, 2)])
        self.assertEqual(coefficient_domain(p, "E", True, 10), [])
        self.assertEqual(coefficient_domain(p, "E", False, 10), [(-10, 10)])

    def test_large_singleton(self):
        n = 10**63 + 1
        p = ((0,), (-n, 1))
        self.assertEqual(coefficient_domain(p, "E", True, representative_radius(p)), [(n, n)])

    def test_compare_with_direct_evaluation(self):
        rng = random.Random(1301)
        for _ in range(200):
            p = tuple(tuple(rng.randint(-5, 5) for _ in range(4)) for _ in range(4))
            for kind in ("L", "E", "D"):
                for positive in (False, True):
                    dom = coefficient_domain(p, kind, positive, 12)
                    direct = {i for i in range(-12, 13)
                              if tail_valid(tuple(evaluate(q, i) for q in p), kind) == positive}
                    self.assertEqual({i for a, b in dom for i in range(a, b + 1)}, direct)

    def test_substitution(self):
        rng = random.Random(71)
        expression = (3, [(5, [(0, 1), (1, 2), (2, 1)]), (-3, [(2, 3)])])
        for _ in range(70):
            x = [rng.randrange(-4, 5) for _ in range(3)]
            d = [rng.randrange(-4, 5) for _ in range(3)]
            v, r = rng.randrange(3), rng.randrange(2)
            p = parameterize(expression, x, d, v, r)
            for k in range(-3, 4):
                for t in range(-1, 4):
                    point = [a + b*t for a, b in zip(x, d)]
                    point[v] += k*t**r
                    a, b, c = point
                    self.assertEqual(evaluate(expand(p, k), t), 3 + 5*a*b*b*c - 3*c**3)


class TestSearch(unittest.TestCase):
    def test_three_synchronized_coordinates(self):
        query = formula([("E", (0, [(23, [(0, 1)]), (-1, [(1, 1)])])),
                         ("E", (0, [(5, [(1, 1)]), (-1, [(2, 1)])]))], [[1], [2]], 3)
        proof = propose(query, "x0\t0\nx1\t0\nx2\t0\n", "slope")
        self.assertEqual(proof["coordinates"], [["0", "1"], ["0", "23"], ["0", "115"]])
        verify_unbounded_certificate(query, proof)

    def test_shift_or_stay(self):
        query = formula([("L", (0, [(1, [(0, 1)])])),
                         ("E", (-43, [(1, [(1, 1)])]))], [[1, 2]], 2)
        self.assertIsNone(propose(query, "x0\t0\nx1\t0\n", "slope"))
        proof = propose(query, "x0\t0\nx1\t0\n", "shift")
        self.assertEqual(proof["base"][1], "43")
        self.assertGreater(verify_unbounded_certificate(query, proof), 0)
        with self.assertRaises(VerificationError):
            propose(query, "x0\t1\nx1\t0\n", "shift")

    def test_boolean_guard_and_minimization(self):
        query = formula([("L", (0, [(-1, [(0, 1)])])), ("B", 1)],
                        [[1, 2]], 2, boolean=True, direction="min")
        proof = propose(query, "x0\t0\nx1\tfalse\n", "shift")
        self.assertEqual(proof["base"][1], "1")
        self.assertLess(verify_unbounded_certificate(query, proof), 0)

    def test_nonlinear_and_no_improvement(self):
        query = formula([("E", (0, [(25, [(0, 2)]), (-1, [(1, 2)])]))], [[1]], 2)
        proof = propose(query, "x0\t0\nx1\t0\n", "slope")
        self.assertEqual(abs(int(proof["coordinates"][1][1])), 5)
        verify_unbounded_certificate(query, proof)
        query = formula([("L", (-1, [(1, [(0, 2)])]))], [[1]], 1)
        self.assertIsNone(propose(query, "x0\t0\n", "shift", steps=8))

    def test_product_needs_two_slopes(self):
        query = formula([], [], 2, objective=(0, [(1, [(0, 1), (1, 1)])]))
        proof = propose(query, "x0\t0\nx1\t0\n", "slope")
        verify_unbounded_certificate(query, proof)
        self.assertIsNone(propose(query, "x0\t0\nx1\t0\n", "slope", steps=0))


if __name__ == "__main__":
    unittest.main()

