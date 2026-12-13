"""The vacuum construction must retain the metric and the supplied observer."""
from functools import lru_cache
from pathlib import Path
import unittest

from developments import flat_family as flat, vacuum
from developments.metric import pairing, spacetime_metric
from developments.observer import observer
from gravity import flat_syntax
from gravity.geometry import checked
from prooflib import forall, imp
import theory
import toposproof as tp
import wire


@lru_cache(maxsize=1)
def plan():
    return checked("FlatFamily")


class Vacuum(unittest.TestCase):
    def test_values(self):
        root = Path(__file__).resolve().parent
        self.assertEqual(flat_syntax.render(), (root / "gravity/FlatSyntax.lean").read_text())
        self.assertEqual(flat.SOURCES, (vacuum.FLAT, vacuum.UNIT, vacuum.RICCI))
        self.assertEqual(flat.states("g", "v"), (vacuum.constant("g"), vacuum.constant("v")))
        self.assertEqual(flat.auxiliaries("s", "g"), (vacuum.constant(pairing("s", "g")),
            vacuum.GAMMA, vacuum.CURVE, vacuum.RICCI, vacuum.FLAT))

    def test_proof(self):
        p = plan()
        self.assertEqual((len(p.steps), sum(len(t.data) for t in p.steps)), (64, 489194))
        self.assertEqual(set(p.axioms), {"add_assoc", "add_comm", "add_neg", "add_zero",
                                        "dist", "mul_assoc", "mul_comm", "mul_one"})
        self.assertEqual(p.targets, ("coordinate_system", "observed_vacuum"))
        row = next(r for r in p.steps if r.name == "observed_vacuum")
        goal = wire.decode(row.data).goal
        t = theory.Theory(flat.signature())
        s, e, g, v = "s", "e", "g", "velocity"
        result = flat.expanded(s, e, g, v)
        def check(theorem):
            body = forall(flat.PARAMS,
                imp(vacuum.system(s, e), imp(spacetime_metric(s, g), theorem)))
            term = tp.elaborate(body, t.ops)
            raw = wire.encode(wire.Packet(t.ctx, [], ["eq", term, term], ["refl"]), t.sorts)
            return wire.decode(raw).goal[1]
        self.assertEqual(goal, check(imp(observer(pairing(s, g), v), result)))
        self.assertNotEqual(goal, check(result))

    def test_comparison(self):
        from dataclasses import replace
        from gravity import flat_replay
        p = plan()
        text = flat_replay.application(p)
        self.assertIn("FlatFamilyBook.goal_observed_vacuum = Flat.goal := rfl", text)
        self.assertIn("FlatFamilyReplay.coordinate_system I", text)
        self.assertIn("FlatFamilyReplay.observed_vacuum I", text)
        self.assertIn("firstCoeff (spatial z) = 1 ∧ firstCoeff (spatial w) = 0", text)
        self.assertIn("tensor z ≠ tensor w ∧ z ≠ w", text)
        self.assertIn("Isometry w z (stretch (E.ident delta)) (grow (E.ident delta))", text)
        with self.assertRaises(ValueError):
            flat_replay.application(replace(p, targets=("coordinate_system", "flat_spacetime")))
        with self.assertRaises(ValueError):
            flat_replay.application(replace(p, axioms=(*p.axioms, "KL")))
