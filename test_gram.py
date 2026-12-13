"""Coordinate and intrinsic presentations of a perfect metric."""
import unittest

from developments import gram as g
from gravity.geometry import checked
import link
from prooflib import app, eq, exists, forall, imp
import theory as th
import toposproof as tp


class Gram(unittest.TestCase):
    def test_duality_and_traces(self):
        plan = checked("Gram")
        self.assertEqual(len(plan.steps), 17)
        self.assertEqual(set(plan.axioms), {"dist", "mul_assoc", "mul_comm"})
        s, e, a, A, z, f = "s", "e", "a", "A", "z", "f"
        p = g.pairing(s, a)
        q = g.projections()
        std, total = g.standard(s, e), g.linear(s)
        coord = g.contraction.scalar_law(s, e, g.matrix_product(s, a), A, z)
        intrinsic = g.rates.scalar(s, p, A, z)
        scope = [(s, g.SUM), (e, g.BASIS), (a, g.GRAM)]
        full = [*scope, (A, g.PAIR), (z, g.R)]
        expected = {
            "gram_dual": forall(scope, imp(total, imp(std, imp(g.perfect(s, a),
                exists(f, g.BASIS, g.dual(p, f, q)))))),
            "gram_dual_unique": forall([*scope, ("u", g.BASIS), ("v", g.BASIS)],
                imp(std, imp(g.perfect(s, a), imp(g.dual(p, "u", q),
                imp(g.dual(p, "v", q), eq("u", "v")))))),
            "gram_scalar": forall(full, imp(total, imp(std, imp(
                g.multilinear(A, 2, False), imp(coord, intrinsic))))),
            "gram_scalar_coordinates": forall(full, imp(std, imp(intrinsic, coord))),
        }
        t, src = th.Theory(g.signature()), g.book()
        rows = {r["name"]: r for r in src["theorems"]}
        for name, statement in expected.items():
            self.assertEqual(tp.elaborate(rows[name]["goal"], t.ops),
                             tp.elaborate(statement, t.ops))
        # A degenerate form need not realize the coordinate functionals.
        rows["gram_dual"]["goal"] = forall(scope, imp(total, imp(std,
            exists(f, g.BASIS, g.dual(p, f, q)))))
        with self.assertRaises(ValueError):
            link.plan(t, src, ["gram_dual"])

    def test_no_parameter_capture(self):
        from prooflib import binders, free
        args = app("_x", "a", "b", "x", "y", "v", "h", "j")
        expected = free(args) | {"s", "mul"}
        for f in (g.matrix_product, g.pairing, g.perfect):
            self.assertEqual(free(f("s", args)), expected)
        self.assertEqual(free(g.dual(g.pairing("s", args), "v", "j")), expected)
        fresh = binders(("a", "b", "v", "v"), args)
        self.assertTrue(free(args).isdisjoint(fresh))
        self.assertEqual(len(set(fresh)), 4)

    def test_symmetric_pairing(self):
        t, src = th.Theory(g.signature()), g.book()
        s, e, a, v, w = "s", "e", "g", "v", "w"
        pairing = g.pairing(s, a)
        rows = {r["name"]: r for r in src["theorems"]}
        target = forall(g.vector_vars(v, w), eq(app(pairing, v, w), app(pairing, w, v)))
        stated = forall(g.DATA, imp(g.linear(s), imp(
            g.standard(s, e), imp(g.symmetric(a), target))))
        self.assertEqual(tp.elaborate(rows["gram_symmetric"]["goal"], t.ops),
                         tp.elaborate(stated, t.ops))
        rows["gram_symmetric"]["goal"] = forall(g.DATA, imp(
            g.linear(s), imp(g.standard(s, e), target)))
        with self.assertRaises(ValueError):
            link.plan(t, src, ["gram_symmetric"])
