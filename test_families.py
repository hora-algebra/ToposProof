"""Keep the actual solution object connected to the chart predicates and certificates."""
from functools import lru_cache
from pathlib import Path
import unittest

from developments import families as f
from developments.conservation import field
from developments.holonomy import bilinear
from developments.koszul import V
from developments.metric import lorentz
from developments.observer import observer
from gravity import family_syntax
from gravity.geometry import checked
from prooflib import app, eq, forall, imp
import theory
import toposproof as tp
import wire


@lru_cache(maxsize=1)
def plan():
    return checked("Families")


class Solutions(unittest.TestCase):
    def test_solution(self):
        root = Path(__file__).resolve().parent
        self.assertEqual(family_syntax.render(), (root / "gravity/FamilySyntax.lean").read_text())
        source = f.solution(*f.NAMES)
        self.assertEqual(source[:3], ["ex", "aux", f.AUX])
        _, geometry, rest = source[3]
        _, causal, (_, source_law, equation) = rest
        g, u = f.unpack("state", 2)
        b, _, _, a, z = f.unpack("aux", 5)
        l, c, s = f.unpack("data", 3)
        # Compare ordered inputs and all seven geometric clauses.
        self.assertEqual(geometry, f.conjunction(f.stage.geometry(
            "s", "e", g, *f.unpack("aux", 5))))
        self.assertEqual(causal, forall([("x", V)], ["conj",
            lorentz(app(b, "x")), observer(app(b, "x"), app(u, "x"))]))
        self.assertEqual(source_law, bilinear(s))
        self.assertEqual(equation, field(b, a, z, l, c, s))
        self.assertNotEqual(equation, field(b, a, z, c, l, s))

    def test_actual_packet(self):
        p = plan()
        self.assertEqual((len(p.steps), sum(len(t.data) for t in p.steps)), (238, 1963017))
        self.assertEqual(set(p.axioms), {"KL", "add_assoc", "add_comm", "add_neg", "add_zero",
            "covers", "describe", "describe_connection", "describe_scalar", "dist",
            "mul_assoc", "mul_comm", "mul_one", "square_zero", "two_halves"})
        row = p.steps[-1]
        self.assertEqual(row.name, "determined_auxiliary")
        t = theory.Theory(f.signature())
        left, right = "aux1", "aux2"
        both = forall([*f.CONTEXT, (left, f.AUX), (right, f.AUX)],
            imp(f.full(*f.NAMES, left), imp(f.full(*f.NAMES, right), eq(left, right))))
        expected = tp.elaborate(both, t.ops)
        raw = wire.encode(wire.Packet(t.ctx, [], eq(expected, expected), ["refl"]), t.sorts)
        self.assertEqual(wire.decode(row.data).goal, wire.decode(raw).goal[1])

    def test_variable_data(self):
        t = theory.Theory(f.signature())
        sol = f.solution(*f.NAMES)
        for name, _ in f.CONTEXT:
            with self.assertRaises(ValueError):
                family_syntax.typed(t, [(k,ty) for k,ty in f.CONTEXT if k != name], sol)

    def test_generic_interface(self):
        from dataclasses import replace
        from gravity import family_replay
        p = plan()
        source = family_replay.application(p)
        self.assertIn("FamiliesBook.goal_determined_auxiliary = uniqueness := rfl", source)
        self.assertEqual(source.count("Model.Satisfies.cons ?_ (description_valid "), 3)
        self.assertIn("FamiliesBook.interpreted_determined_auxiliary (inputs F)", source)
        self.assertIn("FamiliesReplay.determined_auxiliary I", source)
        with self.assertRaises(ValueError):
            family_replay.application(replace(p, targets=("determined_geometry",)))
        with self.assertRaises(ValueError):
            family_replay.application(replace(p, axioms=tuple(k for k in p.axioms if k != "KL")))
