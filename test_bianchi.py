"""Internal Bianchi identities, signs, hypotheses and counterexamples."""
import unittest

from developments import bianchi as b
from gravity.geometry import checked
import link
from prooflib import app, eq, forall, imp
import theory as th
import toposproof as tp


class AlgebraicBianchi(unittest.TestCase):
    def test_first(self):
        t, src = th.Theory(b.signature()), b.book()
        deps, _ = th.examine(t, [th.compiled_row(t, r) for r in src["theorems"]])
        for k in ("curvature_skew", "first_bianchi"):
            self.assertEqual(set(deps[k]), {"add_assoc", "add_comm", "add_neg", "add_zero"})
        self.assertNotIn("two_halves", deps["chart_first_bianchi"])
        p = checked("Bianchi")
        self.assertEqual(len(p.steps), 62)
        self.assertLessEqual({"rate_torsion_free", "observation_unique", "square_transport",
                              "connection_jet", "observed_formula"}, {s.name for s in p.steps})
        F, x, C, u, v, w, j = "F", "x", "C", "u", "v", "w", "j"
        val = lambda m, n, r: app(C, m, n, r, j)
        args = [(u, b.V), (v, b.V), (w, b.V), (j, b.J)]
        swap = forall(args, eq(val(u, v, w), b.neg(val(v, u, w))))
        cycle = forall(args, eq(b.add(b.add(val(u, v, w), val(v, w, u)), val(w, u, v)), b.O))
        goal = forall([(F, b.FIELD), (x, b.V), (C, b.RATE)], imp(b.field_bilinear(F),
            imp(b.torsion_field(F), imp(b.measures(app(F, x), b.along(F, x), C), ["conj", swap, cycle]))))
        row = src["theorems"][-1]
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(goal, t.ops))
        # Torsion-freeness cannot simply be omitted from this derivation.
        h = row["goal"][3][3][3]
        h[2] = h[2][2]
        with self.assertRaises(ValueError):
            link.plan(t, src, ["chart_first_bianchi"])

    def test_connection_with_torsion(self):
        # An independent constant connection on R³. At every point the second
        # argument is acted on by A, B or 0 according to the first basis vector.
        def gamma(u, v):
            return (u[0] * v[1], u[1] * v[2], 0)
        def R(u, v, w):
            return tuple(a - z for a, z in zip(gamma(u, gamma(v, w)), gamma(v, gamma(u, w))))
        e, f, g = (1, 0, 0), (0, 1, 0), (0, 0, 1)
        self.assertNotEqual(gamma(e, f), gamma(f, e))
        self.assertEqual(tuple(map(sum, zip(R(e, f, g), R(f, g, e), R(g, e, f)))), e)


class DifferentialBianchi(unittest.TestCase):
    def test_second_jet(self):
        from developments import second as s
        t, src = th.Theory(s.signature()), s.book()
        p = checked("Second")
        self.assertEqual(len(p.steps), 42)
        self.assertEqual(set(p.axioms),
                         {"add_assoc", "add_comm", "add_neg", "add_zero",
                          "dist", "mul_comm", "mul_one"})
        k, a, u, r, j = "k", "a", "b", "r", "j"
        G, P, C, Z, Y, T = "G", "P", "C", "Z", "Y", "T"
        val = lambda x, y, z: app(T, x, y, z, r, j)
        cycle = forall(s.ARGS, eq(b.add(b.add(val(k, a, u), val(a, u, k)), val(u, k, a)), b.O))
        conditions = [s.torsion_free(G), s.second_symmetric(Z), s.multilinear(G, 2),
                      s.formula(G, P, C), s.derivative(G, P, Z, Y), s.covariant(G, C, Y, T)]

        def target(assumptions):
            result = cycle
            for h in reversed(assumptions):
                result = imp(h, result)
            return forall(s.ALL, result)
        row = src["theorems"][-1]
        self.assertEqual(row["name"], "second_bianchi")
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(target(conditions), t.ops))
        # Drop symmetry of second derivatives.
        row["goal"] = target(conditions[:1] + conditions[2:])
        with self.assertRaises(ValueError):
            link.plan(t, src, ["second_bianchi"])

    def test_noncommuting_formal_derivatives(self):
        # G=P=0 at the origin, so ∇R is the alternation of Z. Although Z
        # is symmetric in the two connection arguments, its first two
        # arguments do not commute. The cyclic sum then need not vanish.
        def z(k, a, b, r):
            return k[0] * a[1] * b[2] * r[2]

        def t(k, a, b, r):
            return z(k, a, b, r) - z(k, b, a, r)
        e, f, g = (1, 0, 0), (0, 1, 0), (0, 0, 1)
        self.assertEqual(t(e, f, g, g) + t(f, g, e, g) + t(g, e, f, g), 1)


class TransportIdentities(unittest.TestCase):
    def test_variation(self):
        from developments import variation as v
        from developments import second as s
        bundle = checked("Variation")
        self.assertEqual(len(bundle.steps), 68)
        self.assertTrue({"nested_variation", "cell_unique", "connection_cell",
                         "advance_commutes", "affine_fixed"} <= {p.name for p in bundle.steps})
        t, src = th.Theory(v.signature()), v.book()
        F, P, Z, C, Y, x = "F", "P", "Z", "C", "Y", "x"
        mixed = next(r for r in src["theorems"] if r["name"] == "hessian_symmetric")
        goal = forall(v.SCOPE, imp(v.field_jet(F, P, 2), imp(v.field_jet(P, Z, 3),
                      forall([(x, v.V)], s.second_symmetric(app(Z, x))))))
        self.assertEqual(tp.elaborate(mixed["goal"], t.ops), tp.elaborate(goal, t.ops))
        formula = forall([(x, v.V)], s.derivative(*(app(f, x) for f in (F, P, Z, Y))))
        for condition in reversed([v.field_bilinear(F), v.field_jet(F, P, 2),
                                   v.field_jet(P, Z, 3), v.calculated(F, P, C), v.field_jet(C, Y, 3)]):
            formula = imp(condition, formula)
        goal = forall([*v.SCOPE, (C, v.TENSOR), (Y, v.NEXT)], formula)
        self.assertEqual(tp.elaborate(src["theorems"][-1]["goal"], t.ops), tp.elaborate(goal, t.ops))

    def test_chart_identity_from_observation(self):
        from developments import identities as ids
        from developments import second as s
        bundle = checked("Identities")
        self.assertEqual(len(bundle.steps), 103)
        self.assertEqual(set(bundle.axioms), {"KL", "add_assoc", "add_comm", "add_neg",
            "add_zero", "covers", "describe", "dist", "mul_assoc", "mul_comm",
            "mul_one", "square_zero"})
        stages = {"observation_unique", "curvature_derivative", "hessian_symmetric",
                  "cyclic_normal", "second_bianchi", "square_transport"}
        self.assertTrue(stages <= {p.name for p in bundle.steps})
        t, src = th.Theory(ids.signature()), ids.book()
        F, C, T, x = "F", "C", "T", "x"
        goal = forall([*ids.FIELDS, (T, ids.NEXT)], imp(b.field_bilinear(F), imp(b.torsion_field(F),
            imp(ids.curvature_field(F, C), imp(ids.covariant_field(F, C, T),
                forall([(x, b.V)], ["conj", s.covariant_skew(app(T, x)), s.bianchi_law(app(T, x))]))))))
        row = src["theorems"][-1]
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(goal, t.ops))
        # Removing observation of C leaves an arbitrary field.
        premises = row["goal"][3][3][3][2][2]
        self.assertEqual(premises[1], ids.curvature_field(F, C))
        row["goal"][3][3][3][2][2] = premises[2]
        with self.assertRaises(ValueError):
            link.plan(t, src, ["chart_second_bianchi"])
