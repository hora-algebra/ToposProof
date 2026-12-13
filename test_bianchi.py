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
