"""Shared open clauses under renaming, weakening and nested binders."""
import unittest

from backend.bindings import Clauses, project
import toposproof as tp


class Bindings(unittest.TestCase):
    def test_support_and_bound_variables(self):
        ctx = [("s", "Prop"), ("e", "Prop"), ("v", "One")]
        # Under two binders the variables are inner, outer, v, e, s, op.
        term = ["all", "Prop", ["ex", "Prop", ["imp", ["var", 4],
            ["conj", ["var", 3], ["conj", ["var", 1], ["var", 5]]]]]]
        small, body = project(ctx, term, ["e", "s", "v"])
        self.assertEqual(small, [("e", "Prop"), ("s", "Prop")])
        self.assertEqual(body, ["all", "Prop", ["ex", "Prop", ["imp", ["var", 2],
            ["conj", ["var", 3], ["conj", ["var", 1], ["var", 4]]]]]])
        self.assertEqual(tp.infer(body, ["Prop"]*3), "Prop")
        with self.assertRaises(ValueError):
            project(ctx, term, ["s", "v"])

    def test_same_name_requires_same_formula(self):
        cs = Clauses(["a", "b"])
        ctx = [("a", ".prop"), ("b", ".prop")]
        p = cs.add(ctx, "Hyp", ["imp", ["var", 0], ["var", 1]])
        q = cs.add(ctx[::-1], "Hyp", ["imp", ["var", 1], ["var", 0]])
        self.assertEqual(p, q)
        with self.assertRaises(ValueError):
            cs.add(ctx, "Hyp", ["imp", ["var", 1], ["var", 0]])
        with self.assertRaises(ValueError):
            cs.add(ctx, "Hyp", ["imp", ["var", 0], ["var", 2]])
