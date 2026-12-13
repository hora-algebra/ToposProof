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


class IsometryFromComponents(unittest.TestCase):
    def test_directions_are_derived(self):
        from developments import preservation as p
        from developments.adjoint import preserves
        from developments.holonomy import parallel
        tree = checked("Preservation")
        self.assertEqual(len(tree.steps), 54)
        self.assertTrue({"extend_differential", "slope_linear", "form_determined",
                         "unique_differential", "preserve_pair", "outward_linear",
                         "pull_pairing"} <= {step.name for step in tree.steps})
        s, e, B, F, H, P = "s", "e", "B", "F", "H", "P"
        basis = p.frame(s, e, p.projections())
        rows = p.book()
        t = th.Theory(p.signature())
        by_name = {r["name"]: r for r in rows["theorems"]}
        expected = forall(p.MAP, imp(basis, imp(p.multilinear(B, 2, False),
            imp(p.multilinear(H, 2, False), imp(p.linear(P, True),
            imp(p.on_basis(e, B, H, P), preserves(B, H, P)))))))
        self.assertEqual(tp.elaborate(by_name["preserve_pair"]["goal"], t.ops),
                         tp.elaborate(expected, t.ops))
        row = by_name["coordinate_parallel"]
        law = imp(p.bilinear(B), imp(p.field_bilinear(F),
            imp(p.coefficients(e, B, F), parallel(B, F))))
        self.assertEqual(tp.elaborate(row["goal"], t.ops),
                         tp.elaborate(forall(p.GEOMETRY, imp(basis, law)), t.ops))
        row["goal"] = forall(p.GEOMETRY, law)
        with self.assertRaises(ValueError):
            link.plan(t, rows, ["coordinate_parallel"])


class IntrinsicConnection(unittest.TestCase):
    def test_intrinsic_characterization(self):
        from developments import metric_field as m
        from developments.bianchi import torsion_field
        from developments.connection import field_bilinear
        from developments.holonomy import parallel
        from wire import matching_descriptions, decode
        plan = checked("MetricField")
        self.assertEqual(len(plan.steps), 129)
        names = {p.name for p in plan.steps}
        self.assertTrue({"levi_civita_field", "lc_parallel", "parallel_lc",
                         "metric_coefficients", "field_torsion", "coordinate_parallel",
                         "recover_variation", "recover_lowered"} <= names)
        # Description is for two functional relations. Neither premise asserts metricity.
        schemas = {key: decode(p.data).premises[p.inputs.index(key)]
                   for p in plan.steps for key in p.inputs if key.startswith("describe")}
        self.assertEqual(set(schemas), {"describe", "describe_connection"})
        self.assertEqual(len(matching_descriptions(list(schemas.values()))), 2)
        t, src = th.Theory(m.signature()), m.book()
        s, e, a, F, K = "s", "e", "g", "F", "K"
        B = m.metric(s, a)
        def intrinsic(G):
            return ["conj", field_bilinear(G), ["conj", torsion_field(G), parallel(B, G)]]
        only = forall([(K, m.FIELD)], imp(intrinsic(K), eq(K, F)))
        unique = exists(F, m.FIELD, ["conj", intrinsic(F), only])
        goal = forall(m.CHART, imp(g.linear(s), imp(g.standard(s, e),
            imp(m.perfect_field(s, a), unique))))
        row = src["theorems"][-1]
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(goal, t.ops))
        # A merely symmetric, degenerate matrix cannot force a unique field.
        row["goal"] = forall(m.CHART, imp(g.linear(s), imp(g.standard(s, e), unique)))
        with self.assertRaises(ValueError):
            link.plan(t, src, ["metric_levi_civita"])
