import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'experiment'))
from trajectory_lift import interpolate_integer


class TrajectoryLiftTests(unittest.TestCase):
    def test_quadratic_and_signed_values(self):
        self.assertEqual(interpolate_integer([-3, -7, -13]), (-3, -3, -1))
        self.assertEqual(interpolate_integer([4, 17, 34]), (4, 11, 2))

    def test_large_offset_and_high_degree(self):
        a = 10**31
        for start in (-15, 2, a):
            y = [5 - a*t**2 + 3*t**6 for t in range(start, start + 8)]
            self.assertEqual(interpolate_integer(y, start), (5, 0, -a, 0, 0, 0, 3))

    def test_no_fractional_coefficients_or_boolean_coercion(self):
        self.assertIsNone(interpolate_integer([0, 0, 1]))
        with self.assertRaises(ValueError):
            interpolate_integer([False, True])
        with self.assertRaises(ValueError):
            interpolate_integer([])

    def test_canonical_zero_and_constant(self):
        self.assertEqual(interpolate_integer([0, 0]), ())
        self.assertEqual(interpolate_integer([3, 3, 3]), (3,))


if __name__ == '__main__':
    unittest.main()

