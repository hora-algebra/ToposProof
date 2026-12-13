"""Check the geometry, direction and sign of the two-chart theorem independently."""
from dataclasses import replace
from functools import lru_cache
from pathlib import Path
import unittest

from developments import families, overlap, square_change as sq
from developments.koszul import HALF, sub
from developments.metric import vector_vars
from developments.ring import add, mul
from gravity import overlap_replay, overlap_syntax
from gravity.geometry import checked
from prooflib import app, eq, forall, free, imp, lam
import theory
import toposproof as tp
import wire


@lru_cache(maxsize=1)
def plan():
    return checked("Overlap")


def normalized(expr):
    t = theory.Theory(overlap.signature())
    x = tp.elaborate(expr, t.ops)
    literal = wire.Packet(t.ctx, [], eq(x, x), ["refl"])
    return wire.decode(wire.encode(literal, t.sorts)).goal[1]


class Overlap(unittest.TestCase):
    def test_context(self):
        root = Path(__file__).resolve().parent
        self.assertEqual(overlap_syntax.render(), (root / "gravity/OverlapSyntax.lean").read_text())
        inputs = overlap.charts(*overlap.NAMES)
        for i, suffix in enumerate(("", "1")):
            full = families.full("s", "e", "data" + suffix, "state" + suffix, "aux" + suffix)
            self.assertEqual(inputs[i], full[1])
        # The only conditions on top of the two geometric clauses are
        # the changes of frame, the metric, the routes and prescribed fields.
        laws = overlap.matching(*overlap.NAMES)
        self.assertEqual(len(laws), 7)
        raw = overlap.t.inputs(*overlap.t.NAMES)[9:]
        forbidden = {"C", "C1", "A", "A1", "z", "z1"}
        self.assertFalse(forbidden & set().union(*(free(x) for x in raw)))
        self.assertEqual(raw[3], sq.compatible("G", "K", "G1", "K1", "P"))

    def test_exact_residual(self):
        def side(suffix, sign):
            x = "x" + suffix
            l, c, S = families.unpack("data" + suffix, 3)
            B, _, _, A, z = families.unpack("aux" + suffix, 5)
            v, w = "v", "w"
            ric = app(A, x, v, w)
            shift = sign(app(l, x), mul(HALF, app(z, x)))
            einstein = add(ric, mul(shift, app(B, x, v, w)))
            return lam(v, sq.V, lam(w, sq.V, sub(einstein, mul(app(c, x), app(S, x, v, w)))))
        def expected(sign):
            before, after = side("", sign), side("1", sign)
            result = forall(vector_vars("v", "w"), eq(
                app(after, app("P", "v"), app("P", "w")), app(before, "v", "w")))
            for h in reversed((*overlap.charts(*overlap.NAMES), *overlap.matching(*overlap.NAMES))):
                result = imp(h, result)
            return normalized(forall(overlap.CONTEXT, result))
        goal = wire.decode(plan().steps[-1].data).goal
        self.assertEqual(goal, expected(sub))
        self.assertNotEqual(goal, expected(add))

    def test_square(self):
        p = plan()
        self.assertEqual((len(p.steps), sum(len(s.data) for s in p.steps)), (47, 747733))
        row = next(t for t in p.steps if t.name == "curvature_change")
        G, K, C, G1, K1, C1, P = (n for n, _ in sq.BOTH)
        route = sq.compatible(G, K, G1, K1, P)
        def assertion(test):
            return normalized(forall(sq.BOTH, imp(sq.measures(G, K, C),
                imp(sq.measures(G1, K1, C1), imp(test, sq.tensor(C, C1, P))))))
        actual = wire.decode(row.data)
        self.assertEqual(actual.goal, assertion(route))
        wrong = assertion(sq.compatible(G1, K1, G, K, P))
        self.assertNotEqual(actual.goal, wrong)
        with self.assertRaises(ValueError):
            replace(actual, goal=wrong).validate()

    def test_replay(self):
        p = plan()
        text = overlap_replay.application(p)
        self.assertIn("OverlapBook.goal_overlap_residual = Overlap.goal := rfl", text)
        self.assertIn("OverlapBook.interpreted_overlap_residual F", text)
        self.assertIn("OverlapReplay.overlap_residual I", text)
        with self.assertRaises(ValueError):
            overlap_replay.application(replace(p, axioms=tuple(k for k in p.axioms if k != "KL")))
        with self.assertRaises(ValueError):
            overlap_replay.application(replace(p, targets=("curvature_change",)))
