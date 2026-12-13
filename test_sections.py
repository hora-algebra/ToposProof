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
