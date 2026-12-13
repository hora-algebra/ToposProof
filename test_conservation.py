"""Internal contraction and conservation, with independent two-dimensional checks."""
from itertools import product
import unittest

from developments import adjoint as a, contracted as c
from gravity.geometry import checked
import link
from prooflib import app, forall, imp
import theory as th
import toposproof as tp


def statements(context, assumptions, goal):
    for p in reversed(assumptions):
        goal = imp(p, goal)
    return forall(context, goal)


class Contraction(unittest.TestCase):
    def test_transport_preserves_metric_skew(self):
        plan = checked("Adjoint")
        self.assertEqual(len(plan.steps), 65)
        self.assertTrue({"freeze_square", "carried_curvature", "read_vanishing",
                         "route_displacement"} <= {step.name for step in plan.steps})
        B, F, C, T, x = "B", "F", "C", "T", "x"
        conclusion = forall([(x, a.V)], c.skew_derivative(app(B, x), app(T, x)))
        assumptions = [a.bilinear(B), a.parallel(B, F), a.trilinear(C), a.curvature_field(F, C),
                       a.covariant_field(F, C, T)]
        t, src = th.Theory(a.signature()), a.book()
        row = src["theorems"][-1]
        goal = statements(a.METRIC, assumptions, conclusion)
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(goal, t.ops))

    def test_double_trace(self):
        plan = checked("Contracted")
        self.assertEqual(len(plan.steps), 26)
        self.assertEqual(set(plan.axioms), {"add_assoc", "add_comm", "add_neg", "add_zero",
                                          "dist", "mul_comm", "mul_one"})
        s, e, f, q, B, T, Q = "s", "e", "f", "q", "B", "T", "Q"
        assumptions = [c.linear(s), c.fubini(s), c.linear_forms(q), c.dual(B, f, q),
                       c.bianchi_law(T), c.covariant_skew(T), c.skew_derivative(B, T),
                       c.contracted(s, e, q, T, Q)]
        t, src = th.Theory(c.signature()), c.book()
        row = src["theorems"][-1]
        goal = statements(c.POINT, assumptions, c.identity(s, e, f, Q))
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(goal, t.ops))
        row["goal"] = statements(c.POINT, assumptions[:6] + assumptions[7:], c.identity(s, e, f, Q))
        with self.assertRaises(ValueError):
            link.plan(t, src, ["contracted_bianchi"])

    def test_independent_nonorthogonal_basis(self):
        # T(k,a,b,v) = k₁ det(a,b) Mv. Alternation and the cyclic identity
        # hold for any M in dimension two. Compare a skew M and the identity.
        basis = ((1, 0), (2, 1))
        dual = ((1, -2), (0, 1))
        pairs = tuple(zip(basis, dual))

        def inner(x, y):
            return sum(u * v for u, v in zip(x, y))

        for i, j in product(range(2), repeat=2):
            self.assertEqual(inner(basis[i], dual[j]), int(i == j))

        def check(M, w):
            def T(k, a, b, v):
                factor = k[0] * (a[0] * b[1] - a[1] * b[0])
                return tuple(factor * r for r in M(v))

            def Q(k, v, u):
                return sum(inner(f, T(k, e, u, v)) for e, f in pairs)

            for k, a, b, v in product(basis, repeat=4):
                self.assertEqual(tuple(map(sum, zip(T(k, a, b, v), T(a, b, k, v),
                                                    T(b, k, a, v)))), (0, 0))
            return sum(Q(e, f, w) for e, f in pairs), sum(Q(w, f, e) for e, f in pairs)

        self.assertEqual(check(lambda v: (-v[1], v[0]), (1, 0)), (-1, -2))
        self.assertEqual(check(lambda v: v, (0, 1)), (1, 0))
