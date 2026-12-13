import copy
import unittest

from developments.fans import impl
from developments.ring import R, add, mul, neg, I, O
from developments.tangent import (PATH, base, book, constant, paths, plus,
                                  scaled, tangent)
from prooflib import eq, exists, forall, imp
import theory as th
import toposproof as tp


class Tangent(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.t = th.Theory(tangent())
        cls.source = book()
        cls.assoc = th.compile_book(cls.t, cls.source, "sum_assoc")
        cls.rows = [th.compiled_row(cls.t, r) for r in cls.source["theorems"]]

    def check_goal(self, k, goal):
        report, _ = th.verify(self.t, th.seal(self.t, self.rows, k))
        self.assertEqual(report["goal"], tp.elaborate(goal, self.t.ops), k)
        return report["dependencies"][k]

    def test_sum_graph(self):
        x, y, s, t = "x", "y", "s", "t"
        p = plus(x, y, s)
        deps = self.check_goal("sum_exists", forall(paths(x, y), imp(
            eq(base(x), base(y)), exists(s, PATH, p))))
        self.assertEqual(deps, ["glue2"])
        self.assertEqual(self.check_goal("sum_unique", forall(paths(x, y, s, t),
                         impl([p, plus(x, y, t)], eq(s, t)))), ["separate2"])
        self.check_goal("sum_base", forall(paths(x, y, s), imp(
            p, ["conj", eq(base(x), base(y)), eq(base(s), base(x))])))
        self.check_goal("sum_comm", forall(paths(x, y, s), imp(p, plus(y, x, s))))
        self.check_goal("sum_zero", forall(paths(x), plus(x, constant(x), x)))
        self.check_goal("sum_inverse", forall(paths(x), plus(scaled(neg(I), x), x, constant(x))))

    def test_associativity(self):
        x, y, z, u, v, p, q = vs = tuple("xyzuvpq")
        premises = [plus(x, y, u), plus(y, z, v), plus(u, z, p), plus(x, v, q)]
        deps = self.check_goal("sum_assoc", forall(paths(*vs), impl(premises, eq(p, q))))
        self.assertTrue({"glue3", "separate2"}.issubset(deps))
        self.assertFalse({"glue2", "KL"}.intersection(deps))
        for missing in ("glue3", "separate2", "repeatR_2"):
            reduced = tangent()
            del reduced["axioms"][missing]
            with self.assertRaisesRegex(ValueError, "reference " + missing):
                th.verify(th.Theory(reduced), self.assoc)

    def test_scalar(self):
        a, c, x, y, z = tuple("acxyz")
        ax = scaled(a, x)
        self.check_goal("scalar_base", forall([(a, R), (x, PATH)], eq(base(ax), base(x))))
        self.check_goal("scalar_zero", forall(paths(x), eq(scaled(O, x), constant(x))))
        self.check_goal("scalar_one", forall(paths(x), eq(scaled(I, x), x)))
        slots = [(a, R), (c, R), (x, PATH)]
        self.check_goal("scalar_assoc", forall(
            slots, eq(scaled(a, scaled(c, x)), scaled(mul(a, c), x))))
        self.check_goal("scalar_sum", forall(
            slots, plus(ax, scaled(c, x), scaled(add(a, c), x))))
        self.check_goal("scalar_distributes", forall([(a, R), *paths(x, y, z)],
            imp(plus(x, y, z), plus(ax, scaled(a, y), scaled(a, z)))))

    def test_missing_base_condition(self):
        source = copy.deepcopy(self.source)
        row = next(r for r in source["theorems"] if r["name"] == "sum_exists")
        # Keep the derivation but try to publish unconditional addition.
        row["goal"][3][3] = row["goal"][3][3][2]
        with self.assertRaisesRegex(ValueError, "rule does not match"):
            th.compile_book(self.t, source, "sum_exists")
