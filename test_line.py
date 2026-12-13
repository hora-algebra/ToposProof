"""One-dimensional ambient space. No finite generation of subobjects assumed."""
import unittest

from developments import line as L, linear, complement
from prooflib import eq, exists, forall, imp
import theory as th
import toposproof as tp


class ScalarLine(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.t = th.Theory(L.field())
        cls.rows = [th.compiled_row(cls.t, row) for row in L.book()["theorems"]]
        cls.cert = th.compile_book(cls.t, L.book())

    def test_vector_space_interpretation(self):
        src = th.Theory(linear.space())
        model = th.Interpretation(src, self.t, L.as_space())
        # The principle about the scalar line specializes precisely the projection of R1.
        hyp = linear.closed("p")
        body = exists("f", linear.END, complement.retract("p", "f"))
        general = forall([("p", linear.PRED)], imp(hyp, body))
        specialized = model.term(tp.elaborate(general, src.ops))
        self.assertEqual(specialized, tp.elaborate(L.reducible(), self.t.ops))

    def test_rank_and_equivalence(self):
        basis = th.seal(self.t, self.rows, "basis_one")
        self.assertEqual(set(basis["assumptions"]), {"mul_one", "mul_comm"})
        report, core = th.verify(self.t, self.cert)
        goal = eq(L.reducible(), forall([("p", "Prop")], ["disj", "p", imp("p", ["bot"])]))
        self.assertEqual(report["goal"], tp.elaborate(goal, self.t.ops))
        self.assertNotIn("em", self.t.axioms)
        self.assertNotIn("reducible", self.t.axioms)
        tp.replay(core)

    def test_asymmetric_requirements(self):
        rev = th.seal(self.t, self.rows, "reducible_implies_em")
        pos = th.seal(self.t, self.rows, "em_implies_reducible")
        ring = L.field()
        del ring["axioms"]["field"]
        th.verify(th.Theory(ring), rev)
        with self.assertRaisesRegex(ValueError, "reference field"):
            th.verify(th.Theory(ring), pos)
        trivial = L.field()
        del trivial["axioms"]["nontrivial"]
        th.verify(th.Theory(trivial), pos)
        with self.assertRaisesRegex(ValueError, "reference nontrivial"):
            th.verify(th.Theory(trivial), rev)
