"""Check the metric and curvature derivations before invoking any host."""
from pathlib import Path
import unittest

from developments import jets, koszul, metric
from gravity.geometry import bridge, checked
from gravity.signature import generate
import link
import theory as th
import toposproof as tp
import wire

ROOT = Path(__file__).resolve().parent


class Geometry(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.spec = jets.signature()
        cls.theory = th.Theory(cls.spec)
        cls.book = jets.book()
        rows = [th.compiled_row(cls.theory, r) for r in cls.book["theorems"]]
        cls.deps, cls.edges = th.examine(cls.theory, rows)
        cls.forms = {r["name"]: r["goal"] for r in rows}

    def test_koszul_signature(self):
        self.assertEqual((ROOT / "gravity/KoszulSyntax.lean").read_text(),
                         generate(self.spec, "Koszul"))
        self.assertEqual(self.theory.sorts, ["D", "Index", "R"])
        self.assertTrue(wire.matching_descriptions([self.theory.axioms["describe"]]))

    def test_hypotheses(self):
        self.assertEqual(self.deps["slope_functional"], ["KL"])
        self.assertEqual(self.deps["spacetime_separates"], [])
        self.assertEqual(self.deps["christoffel_symmetric"], ["add_comm"])
        self.assertNotIn("KL", self.deps["levi_civita"])
        self.assertNotIn("describe", self.deps["levi_civita"])
        self.assertIn("two_halves", self.deps["levi_civita"])
        self.assertEqual(set(self.deps["levi_civita_from_paths"]),
                         set(self.deps["levi_civita"]) | {"KL", "describe"})
        self.assertNotIn("christoffel_law", self.edges["koszul_forced"])
        for key in ("KL", "two_halves", "describe"):
            spec = jets.signature()
            del spec["axioms"][key]
            with self.assertRaisesRegex(ValueError, "unknown or forward reference"):
                link.plan(th.Theory(spec), self.book)

    def test_metric_targets(self):
        bundle = checked("Metric")
        self.assertEqual(len(bundle.steps), 32)
        self.assertEqual(sum(len(x.data) for x in bundle.steps), 68368)
        self.assertIn("describe_valid I", bridge("Metric", bundle))
        self.assertEqual(set(bundle.axioms), set(self.deps["levi_civita_from_paths"]))
        # Compare against the exact open sequent obtained by lowering the whole book.
        single = th.compile_book(self.theory, self.book, "levi_civita_from_paths")
        packet, _ = wire.from_theory(self.theory, single)
        self.assertEqual(packet.goal, self.forms["levi_civita_from_paths"])
        self.assertEqual(wire.decode(wire.encode(packet, self.theory.sorts)).goal,
                         wire.decode(bundle.steps[-1].data).goal)

    def test_constructor_and_jet_statements(self):
        # The two existence claims and their uniqueness clauses must all be present.
        p = self.forms["levi_civita_from_paths"]
        for _ in range(4):
            self.assertEqual(p[0], "all")
            p = p[2]
        for _ in range(4):
            self.assertEqual(p[0], "imp")
            p = p[2]
        self.assertEqual(p[:2], ["ex", koszul.JET])
        first, second = p[2][1:]
        self.assertEqual(first[0], "conj")
        self.assertEqual(first[2][:2], ["all", koszul.JET])
        self.assertEqual(first[2][2][2], ["eq", ["var", 0], ["var", 1]])
        self.assertEqual(second[:2], ["ex", koszul.CONNECTION])
        self.assertEqual(second[2][0], "conj")
        self.assertEqual(second[2][2][:2], ["all", koszul.CONNECTION])
        self.assertEqual(second[2][2][2][2], ["eq", ["var", 0], ["var", 1]])
        self.assertEqual(len(metric.FRAME), 4)
        frame = metric.frame_law("q")
        self.assertEqual(frame[1][1][2], metric.neg(metric.I))
        proposition = tp.elaborate(frame, ("q", *metric.FRAME, *self.theory.ops))
        ctx = [metric.PAIR] + [koszul.V] * 4 + self.theory.ctx
        self.assertEqual(tp.infer(proposition, ctx), tp.PROP)
