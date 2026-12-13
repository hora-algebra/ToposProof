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


class ParallelVariation(unittest.TestCase):
    def test_sides(self):
        from developments import parallel as p
        q = checked("Parallel")
        self.assertEqual(len(q.steps), 24)
        self.assertNotIn("KL", q.axioms)
        self.assertIn("square_zero", q.axioms)
        t, src = th.Theory(p.signature()), p.book()
        rows = {r["name"]: r["goal"] for r in src["theorems"]}
        P, Q = p.outward("L", "d"), p.inward("L", "d")
        for name, target in (("outward_inward", p.inverse(P, Q)), ("inward_outward", p.inverse(Q, P)),
                             ("outward_linear", p.linear(P, True)), ("inward_linear", p.linear(Q, True))):
            goal = forall(p.EDGE, imp(p.linear("L", True), target))
            self.assertEqual(tp.elaborate(rows[name], t.ops), tp.elaborate(goal, t.ops))
        missing = p.signature()
        del missing["axioms"]["square_zero"]
        with self.assertRaises(ValueError):
            link.plan(th.Theory(missing), src, ["outward_inward"])

    def test_curvature_correction(self):
        from developments import carried as c
        from developments import second as s
        from prooflib import subst
        plan = checked("Carried")
        self.assertEqual(len(plan.steps), 25)
        self.assertTrue({"carried_input_0", "carried_input_1", "carried_input_2",
                         "moving_argument"} <= {p.name for p in plan.steps})
        F, k, C, N, d, T, Y = "F", "k", "C", "N", "d", "T", "Y"
        # The fixed-direction reduction must preserve all four terms.
        given = s.covariant(F, C, Y, T)
        self.assertEqual(subst(given[3], given[1], k), c.corrected(
            app(F, k), C, app(Y, k), app(T, k)))
        t, src = th.Theory(c.signature()), c.book()
        law = c.corrected("L", C, Y, T)
        row = src["theorems"][-1]
        def goal(P):
            return forall(c.FULL, imp(c.multilinear(N, 3), imp(c.expansion(C, N, Y, d),
                imp(law, c.variation(P, d, C, N, T)))))
        self.assertEqual(tp.elaborate(row["goal"], t.ops),
                         tp.elaborate(goal(c.outward("L", d)), t.ops))
        row["goal"] = goal(c.pa.inward("L", d))
        with self.assertRaises(ValueError):
            link.plan(t, src, ["carried_curvature"])


class MetricCompatibility(unittest.TestCase):
    def test_edge_characterization(self):
        from developments import compatibility as c
        tree = checked("Compatibility")
        self.assertEqual(len(tree.steps), 23)
        self.assertTrue({"freeze_metric_term", "pull_pairing", "bilinear_change"} <= {
            p.name for p in tree.steps})
        t, src = th.Theory(c.signature()), c.book()
        B, F = "B", "F"
        x, k, d, v, w = "x", "k", "d", "v", "w"
        y = c.advance(x, d, k)
        expansion = forall(c.ARGS, eq(app(B, y, v, w), c.affine(app(B, x, v, w), c.add(
            app(B, x, app(F, x, k, v), w), app(B, x, v, app(F, x, k, w))), d)))
        iso = h.parallel(B, F)
        for row, a, z in zip(src["theorems"][-2:], [expansion, iso], [iso, expansion]):
            goal = forall(c.DATA, imp(c.bilinear(B), imp(a, z)))
            self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(goal, t.ops))
        # The reverse implication does not give metricity for arbitrary F.
        row["goal"] = forall(c.DATA, imp(c.bilinear(B), expansion))
        with self.assertRaises(ValueError):
            link.plan(t, src, ["parallel_compatible"])
