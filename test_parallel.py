"""Parallel transport, curvature and metric conditions on an internal chart."""
import unittest

from developments import holonomy as h
from gravity.geometry import checked
import link
from prooflib import app, eq, forall, imp
import theory as th
import toposproof as tp


class Isometry(unittest.TestCase):
    def test_skew_from_observation(self):
        tree = checked("Holonomy")
        self.assertEqual(len(tree.steps), 39)
        self.assertEqual(set(tree.axioms), {"KL", "add_assoc", "add_comm", "add_neg",
            "add_zero", "covers", "dist", "mul_assoc", "mul_comm", "square_zero"})
        self.assertTrue({"skew_from_square", "mixed_unique", "freeze_square",
                         "two_edge_isometry", "route_displacement"} <= {p.name for p in tree.steps})
        F, x, C, B = "F", "x", "C", "B"
        a, b, v, w = "a", "b", "v", "w"
        skew = forall(h.vector_vars(a, b, v, w),
            eq(h.add(app(B, x, app(C, a, b, v), w), app(B, x, v, app(C, a, b, w))), h.O))
        src, t = h.book(), th.Theory(h.signature())
        goal = forall([(B, h.PAIRING), (F, h.FIELD), (x, h.V), (C, h.RATE)],
            imp(h.bilinear(B), imp(h.parallel(B, F), imp(h.measures(app(F, x), h.along(F, x), C), skew))))
        row = src["theorems"][-1]
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(goal, t.ops))
        premise = row["goal"][3][3][3][3]
        self.assertEqual(premise[2][1], h.parallel(B, F))
        premise[2] = premise[2][2]
        with self.assertRaises(ValueError):
            link.plan(t, src, ["curvature_skew_adjoint"])

    def test_nonmetric_connection(self):
        # Γ(e1,e1)=e2 and Γ(e2,e2)=e2, all mixed coefficients zero.
        # It is torsion-free but incompatible with the Euclidean metric.
        def gamma(u, v):
            return (0, u[0] * v[0] + u[1] * v[1])

        def curvature(u, v, w):
            return tuple(a - b for a, b in zip(gamma(u, gamma(v, w)), gamma(v, gamma(u, w))))

        def inner(u, v):
            return sum(x * y for x, y in zip(u, v))
        e, f = (1, 0), (0, 1)
        self.assertEqual(inner(gamma(e, e), f) + inner(e, gamma(e, f)), 1)
        self.assertEqual(inner(curvature(e, f, e), f) + inner(e, curvature(e, f, f)), -1)
