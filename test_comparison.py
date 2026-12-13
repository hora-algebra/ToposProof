"""Read the tensor equation from the actual interpreted residual certificate."""
from pathlib import Path
import unittest

from comparison import packet
from developments import field_law as f
from developments.koszul import HALF, sub
from developments.ring import add, mul
import link
from prooflib import app, eq, forall, imp, lam
import theory
import toposproof as tp
import verify_lean


class Residual(unittest.TestCase):
    def test_generated_proof(self):
        p = packet.plan()
        self.assertEqual(len(p.steps), 6)
        self.assertEqual(sum(len(r.data) for r in p.steps), 3320)
        self.assertEqual(set(p.axioms), {"add_assoc", "add_comm", "add_neg", "add_zero"})
        root = Path(__file__).resolve().parent
        self.assertEqual(packet.render(), (root / "comparison/Packet.lean").read_text())
        modules, graph = verify_lean.sources(["comparison"])
        audit = (root / "TrackAudit.lean").read_text()
        for module in verify_lean.LOCAL:
            self.assertIn("`" + module, audit)
        self.assertTrue({"comparison.Naturality", "comparison.Solutions",
                         "comparison.Smooth", "comparison.Atlas", "comparison.Curvature",
                         "comparison.Derivative", "comparison.CoordinateSyntax",
                         "comparison.Applied", "comparison.Covariance",
                         "comparison.FrameDescent", "comparison.Causal",
                         "comparison.SignTest", "comparison.TimeLaws",
                         "comparison.MixedRead", "comparison.Shift", "comparison.Along",
                         "comparison.JetSyntax", "comparison.Specialize"} <= set(modules))
        self.assertTrue({"GR.SheafCorrespondence", "metatheory.Link", "gravity.Koszul",
                         "comparison.Field", "comparison.Packet", "comparison.Pullback",
                         "GR.SheafNaturality", "GR.SheafCharts", "GR.OpenEinstein",
                         "GR.AtlasEquiv", "gravity.Four"} <= graph.keys())

    def test_sign_and_quantifiers(self):
        t, src = theory.Theory(f.signature()), f.book()
        i = "i"
        ricci, metric, scalar, cosmological, coupling, source = [app(k, i) for k in f.NAMES]
        lhs = add(ricci, mul(sub(cosmological, mul(HALF, scalar)), metric))
        rhs = mul(coupling, source)
        zero = eq(lam(i, f.J, sub(lhs, rhs)), lam(i, f.J, f.O))
        def statement(b):
            at = forall([(i, f.J)], eq(b, rhs))
            return forall(f.FIELDS, ["conj", imp(zero, at), imp(at, zero)])
        row = src["theorems"][-1]
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(statement(lhs), t.ops))
        row["goal"] = statement(add(ricci, mul(add(cosmological, mul(HALF, scalar)), metric)))
        with self.assertRaises(ValueError):
            link.plan(t, src, ["residual_iff"])


class Coordinates(unittest.TestCase):
    def test_generated_terms(self):
        from comparison import coordinates as c
        root = Path(__file__).resolve().parent
        self.assertEqual(c.render(), (root / "comparison/CoordinateSyntax.lean").read_text())
        specs = {name: (p, s) for name, p, s in c.operations()}
        self.assertEqual(set(specs), {"addFour", "matrix", "pair", "gamma", "extend",
                                     "rates", "edge", "curve", "ric", "scalar", "value"})
        t = theory.Theory(c.koszul.signature())
        params, _ = specs["matrix"]
        # The matrix acts on a column. Keep both directions of each index
        # independent so the test detects an accidental transpose.
        i, j, v = "i", "j", "v"
        body = lam(v, c.koszul.V, lam(i, c.koszul.J, app("s",
            lam(j, c.koszul.J, mul(app("g", i, j), app(v, j))))))
        self.assertEqual(c.typed(t, params, body), c.typed(t, *specs["matrix"]))
        with self.assertRaises(ValueError):
            c.typed(t, params[1:], body)
        wrong = lam(v, c.koszul.V, lam(i, c.koszul.J, app("s",
            lam(j, c.koszul.J, mul(app("g", j, i), app(v, j))))))
        self.assertNotEqual(c.typed(t, params, wrong), c.typed(t, *specs["matrix"]))

    def test_open_hypotheses(self):
        from comparison import conditions as c
        root = Path(__file__).resolve().parent
        self.assertEqual(c.render(), (root / "comparison/Conditions.lean").read_text())
        terms = {name: body for name, _, body in c.conditions()}
        self.assertEqual(terms["signature"][1], terms["perfect"])
        t = theory.Theory(c.koszul.signature())
        params = (("s", c.metric.SUM), ("g", c.koszul.GRAM))
        _, body, _ = c.typed(t, params, terms["perfect"])
        self.assertEqual(body[2][0], "ex")
        # Read both inverse laws independently. Interchanging their order
        # or forgetting one direction must affect the extracted formula.
        _, a, b = body[2][2][2]
        self.assertEqual((a[0], b[0]), ("all", "all"))
        self.assertNotEqual(a, b)

    def test_local_frame_predicate(self):
        from comparison import conditions as c
        from developments.ring import I, O, neg
        from prooflib import exists
        m = c.metric
        terms = {name: body for name, _, body in c.conditions()}
        e = ("a", "b", "c", "d")
        gram = m.conjunction([
            eq(app("B", v, w), O if i != j else (neg(I) if i == 0 else I))
            for i, v in enumerate(e) for j, w in enumerate(e)
        ])
        x = [mul(neg(app("B", e[0], "v")), app(e[0], "i"))] + [
            mul(app("B", w, "v"), app(w, "i")) for w in e[1:]]
        spans = forall([("v", m.V), ("i", m.J)], eq(
            app("v", "i"), add(add(x[0], x[1]), add(x[2], x[3]))))
        expected = ["conj", gram, spans]
        for v in reversed(e):
            expected = exists(v, m.V, expected)
        t = theory.Theory(c.koszul.signature())
        params = (("B", m.PAIR),)
        self.assertEqual(c.typed(t, params, terms["lorentz"]), c.typed(t, params, expected))
        self.assertEqual(terms["signature"][2], m.lorentz(m.pairing("s", "g")))


class Observer(unittest.TestCase):
    def test_linked_time_laws(self):
        from comparison import time_laws
        p = time_laws.plan()
        self.assertEqual(len(p.steps), 9)
        self.assertEqual(sum(len(r.data) for r in p.steps), 6756)
        self.assertEqual(set(p.axioms), {"mul_assoc", "mul_one", "mul_comm",
                                         "add_assoc", "add_neg", "add_comm", "add_zero"})
        root = Path(__file__).resolve().parent
        self.assertEqual(time_laws.render(), (root / "comparison/TimeLaws.lean").read_text())

    def test_timelike_sign_and_scope(self):
        from developments import observer as obs
        from developments.ring import I, R, neg
        from prooflib import exists
        t = theory.Theory(obs.signature())
        src = obs.book()
        row = src["theorems"][-1]
        self.assertEqual(row["name"], "local_observer")
        def expected(modify):
            q = modify(app("B", "v", "v"))
            sign = exists("t", R, eq(mul(mul("t", "t"), q), I))
            return forall([("B", obs.PAIR)], imp(obs.lorentz("B"), exists("v", obs.V, sign)))
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(expected(neg), t.ops))
        # Reversing the sign would certify the opposite convention.
        row["goal"] = expected(lambda v: v)
        with self.assertRaises(ValueError):
            link.plan(t, src, ["local_observer"])
        # Substitution into a sign test must leave this parameter free.
        self.assertNotEqual(obs.negative("t")[1], "t")
        self.assertNotEqual(obs.unit_square("a")[1], "a")
