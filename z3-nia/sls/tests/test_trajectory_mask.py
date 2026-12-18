"""A tiny exhaustive oracle for deleting coordinates from accepted displacements."""
from itertools import product
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'experiment'))
from ray_domain_search import along, tail_valid
from trajectory_mask import search


def query(literals, clauses, count=3, obj=None, direction='max'):
    return dict(variables={j: ('I', f'x{j}') for j in range(count)},
                direction=direction, clauses=clauses, literals=dict(enumerate(literals, 1)),
                objective=obj or (0, [(1, [(0, 1)])]))


def equal(a, b):
    return 'E', (0, [(1, [(a, 1)]), (-1, [(b, 1)])])


def valid(q, x, d):
    obj = along(q['objective'], x, d)
    if len(obj) == 1 or (obj[-1] > 0) != (q['direction'] == 'max'):
        return False
    truths = {j: tail_valid(along(p, x, d), k) for j, (k, p) in q['literals'].items()}
    return all(any(truths[abs(l)] == (l > 0) for l in clause) for clause in q['clauses'])


class MaskTest(unittest.TestCase):
    def test_alternative_witness(self):
        q = query([equal(0, 1), equal(0, 2), ('L', (-1, [(1, [(1, 1)])]))],
                  [[1, 2], [3]])
        result = search(q, [0, 0, 0], [1, 1, 1])
        self.assertEqual(result.direction, (1, 0, 1))
        self.assertEqual(result.status, 'witness')

    def test_objective_cancellation_can_require_dropping_an_objective_variable(self):
        q = query([], [], count=2, obj=(0, [(1, [(0, 1)]), (-1, [(1, 2)])]))
        self.assertEqual(search(q, [0, 0], [2, 1]).direction, (2, 0))

    def test_exhaustion_only_concerns_subsets_of_this_direction(self):
        q = query([('L', (-1, [(1, [(0, 1)])]))], [[1]])
        self.assertEqual(search(q, [0]*3, [1]*3).status, 'exhausted')
        self.assertEqual(search(q, [0]*3, [1]*3, limit=1).status, 'limit')
        self.assertEqual(search(q, [0]*3, [1]*3, seconds=0).status, 'limit')
        self.assertEqual(search(q, [0]*3, [1]*3, evaluations=0).status, 'limit')

    def test_agrees_with_exhaustive_subset_check_on_small_formulas(self):
        rng = random.Random(1349)
        for _ in range(150):
            def poly():
                return (rng.randint(-2, 2), [(rng.choice((-1, 1)), [(rng.randrange(4), rng.randint(1, 3))])
                                              for _ in range(3)])
            q = query([(rng.choice(('E','L')), poly()) for _ in range(5)],
                      [[rng.choice((-1, 1))*rng.randint(1, 5) for _ in range(3)] for _ in range(4)],
                      count=4, obj=poly(), direction=rng.choice(('min', 'max')))
            y = [rng.randint(-2, 2) for _ in range(4)]
            x = [rng.randint(-2, 2) for _ in range(4)]
            possible = any(valid(q, x, [(b-a)*bit for a,b,bit in zip(y,x,mask)])
                           for mask in product((0,1), repeat=4))
            result = search(q, y, x, limit=32, seconds=10)
            self.assertEqual(result.status, 'witness' if possible else 'exhausted')
            if possible:
                self.assertTrue(valid(q, x, result.direction))


if __name__ == '__main__':
    unittest.main()

