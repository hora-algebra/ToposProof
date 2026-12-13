"""Trace fields and the distinction between local existence and a section."""
import unittest

from developments import sections as s
from gravity.geometry import bridge, checked
import link
from prooflib import app, eq, exists, forall, imp
import theory as th
import toposproof as tp
import wire


class Sections(unittest.TestCase):
    def test_description(self):
        p = checked("Sections")
        self.assertEqual(len(p.steps), 42)
        self.assertEqual(set(p.axioms), {"describe_scalar", "dist", "mul_assoc", "mul_comm"})
        row = next(r for r in p.steps if "describe_scalar" in r.inputs)
        premise = wire.decode(row.data).premises[row.inputs.index("describe_scalar")]
        schemas = wire.matching_descriptions([premise])
        self.assertEqual(schemas, [(["arr", ["atom", "s1"], ["atom", "s2"]], ["atom", "s2"])])
        self.assertIn("(description_valid ", bridge("Sections", p))
        t, src = th.Theory(s.signature()), s.book()
        point = link.plan(t, src, ["unique_ricci_field", "unique_scalar_value", "scalar_pointwise"])
        self.assertNotIn("describe_scalar", point.axioms)
        self.assertIn("scalar_values_agree", {r.name for r in p.steps})
        spec = s.signature()
        del spec["axioms"]["describe_scalar"]
        with self.assertRaises(ValueError):
            link.plan(th.Theory(spec), src, ["unique_scalar_field"])

    def test_scalar_field(self):
        t, src = th.Theory(s.signature()), s.book()
        total, e, g, B, A, x, z, u = "s", "e", "g", "B", "A", "x", "z", "u"
        def field(f):
            return forall([(x, s.V)], s.scalar(total, app(B, x), app(A, x), app(f, x)))
        unique = forall([(u, s.COV)], imp(field(u), eq(u, z)))
        goal = exists(z, s.COV, ["conj", field(z), unique])
        conditions = s.linear(total), s.fubini(total), s.standard(total, e), s.perfect_field(total, g), \
            s.represents(total, g, B), s.bilinear(A)
        def statement(laws):
            result = goal
            for h in reversed(laws):
                result = imp(h, result)
            return forall(s.FIELDS, result)
        row = src["theorems"][-1]
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(statement(conditions), t.ops))
        row["goal"] = statement(conditions[:-1])
        with self.assertRaises(ValueError):
            link.plan(t, src, ["unique_scalar_field"])


class AllFields(unittest.TestCase):
    def test_fields_from_metric(self):
        from developments import realization as r
        from developments.bianchi import torsion_field
        from developments.connection import field_bilinear
        from developments.holonomy import parallel
        p = checked("Realization")
        self.assertEqual(len(p.steps), 233)
        self.assertEqual({a for a in p.axioms if a.startswith("describe")},
                         {"describe", "describe_scalar", "describe_connection"})
        self.assertTrue({"lc_parallel", "parallel_lc", "unique_curvature_field",
                         "unique_ricci_field", "unique_scalar_field", "trilinear_field"}
                        <= {step.name for step in p.steps})
        t, src = th.Theory(r.signature()), r.book()
        total, e, g, B, F, C, A, z = r.VALUES
        data = exists(z, r.COV, r.scalar_field(total, B, A, z))
        data = exists(A, r.PAIRING, ["conj", r.ricci_field(total, C, A), data])
        data = exists(C, r.TENSOR, ["conj", r.curvature_field(F, C), data])
        geometry = ["conj", field_bilinear(F), ["conj", torsion_field(F), parallel(B, F)]]
        data = exists(F, r.FIELD, ["conj", geometry, data])
        data = exists(B, r.PAIRING, ["conj", r.represents(total, g, B), data])
        goal = forall(r.CHART, imp(r.system(total, e), imp(r.perfect_field(total, g), data)))
        row = src["theorems"][-1]
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(goal, t.ops))
        # The linear hypotheses belong to the generated proof of a section.
        self.assertTrue(any(x.name == "scalar_functional" for x in p.steps))
        self.assertEqual(bridge("Realization", p).count("(description_valid "), 2)


class MetricSource(unittest.TestCase):
    def test_field_law_from_coordinates(self):
        from developments import metric_source as m, realization as r
        from developments import conservation as c
        from developments.trace import linear
        p = checked("MetricSource")
        self.assertEqual(len(p.steps), 389)
        self.assertTrue({"metric_dual_basis", "fields_from_metric", "lc_intrinsic",
                         "covariant_pair_exists", "linear_scalar_jet", "constant_source",
                         "conservation_of_regular", "variable_source", "source_rate"}
                        <= {r.name for r in p.steps})
        total, e, g, B, F, C, A, z, x, l, k, S = m.NAMES
        laws = [r.system(total, e), r.perfect_field(total, g), r.represents(total, g, B),
                m.lc(total, e, g, F), r.curvature_field(F, C), r.ricci_field(total, C, A),
                r.scalar_field(total, B, A, z), c.field(B, A, z, l, k, S)]
        f, W, u = "f", "W", "u"
        basis = m.dual_basis(B, x)
        rate = m.unique(W, m.PAIR_RATE, "W2", lambda t: c.pair_jet(F, S, x, t))

        def expected(conditions, answer):
            data = exists(W, m.PAIR_RATE, ["conj", rate[3], answer])
            goal = exists(f, m.BASIS, ["conj", basis[3], data])
            for h in reversed(conditions):
                goal = imp(h, goal)
            return forall(m.COUPLED, goal)

        t, src = th.Theory(m.signature()), m.book()
        rows = {r["name"]: tp.elaborate(r["goal"], t.ops)
                for r in src["theorems"] if r["name"] in ("lc_response", "lc_conservation")}
        change = c.variable_law(total, e, f, l, x, k, S, W, u)
        response = exists(u, m.COV, ["conj", ["conj", c.scalar_jet(k, x, u), linear(u)], change])
        self.assertEqual(rows["lc_response"], tp.elaborate(expected(laws, response), t.ops))
        fixed = [*laws, c.stationary(k, x), c.stationary(l, x), c.regular(app(k, x))]
        target = expected(fixed, c.vanishes(total, e, f, W))
        self.assertEqual(rows["lc_conservation"], tp.elaborate(target, t.ops))


class Spacetime(unittest.TestCase):
    def test_every_metric_every_solution(self):
        from pathlib import Path
        from developments import spacetime as a, realization as r
        from gravity.readout import SPECS
        here = Path(__file__).resolve().parent
        self.assertEqual((here / "gravity/SpacetimeSyntax.lean").read_text(), SPECS["Spacetime"]())
        t, src = th.Theory(a.signature()), a.book()
        ends = {"source_response", "metric_conservation", "chart_from_four"}
        rows = {z["name"]: z["goal"] for z in src["theorems"] if z["name"] in ends}
        s, e, g = a.NAMES[:3]
        conditions = a.assumptions_for(*a.NAMES)
        # Read the two conclusions independently of the proof constructing the frame.
        def rest(name):
            goal = rows[name]
            for n in a.NAMES:
                self.assertEqual(goal[:2], ["all", n])
                goal = goal[3]
            for law in conditions[:8]:
                self.assertEqual(goal[:2], ["imp", law])
                goal = goal[2]
            return goal

        both = ["conj", rest("source_response"), rest("metric_conservation")]
        for law in reversed(conditions[2:8]):
            both = imp(law, both)
        result = ["conj", r.realization(s, e, g), forall((*a.STAGES, *a.MATTER), both)]
        family = forall([a.CHART[2]], imp(r.perfect_field(s, g), result))
        claim = exists(s, a.SUM, exists(e, a.BASIS, ["conj", r.system(s, e), family]))
        expected = imp(a.finite(), claim)
        self.assertEqual(tp.elaborate(rows["chart_from_four"], t.ops), tp.elaborate(expected, t.ops))
