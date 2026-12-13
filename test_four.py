"""Connect the label sheaf to the literal premise of the internal four-frame proof."""
from pathlib import Path
import unittest

from developments import four as f
from gravity.geometry import bridge, checked
from gravity.readout import four_syntax
import link
from prooflib import app, eq, exists, forall, imp
import theory as th
import toposproof as tp

ROOT = Path(__file__).resolve().parent


class Coordinates(unittest.TestCase):
    def test_readout(self):
        self.assertEqual((ROOT / "gravity/FourSyntax.lean").read_text(), four_syntax())
        p = checked("Four")
        self.assertEqual(len(p.steps), 39)
        self.assertEqual(set(p.axioms), {"add_assoc", "add_comm", "add_neg", "add_zero",
                                         "dist", "mul_comm", "mul_one"})
        self.assertTrue({"label_cases", "four_fubini", "four_linear", "projection_linear",
                         "four_kronecker", "four_reconstruction"} <= {r.name for r in p.steps})
        text = bridge("Four", p)
        self.assertIn("import gravity.Four\n", text)
        self.assertIn("Four.system (frame_from_four Four.I)", text)
        self.assertIn("#print axioms standard_frame", text)

    def test_exhaustion_and_table(self):
        s, e, i = "s", "e", "i"
        t, src = th.Theory(f.signature()), f.book()
        labels = ["a", "b", "c", "d"]
        a, b, c, d = [eq(i, j) for j in labels]
        cover = forall([(i, f.J)], ["disj", ["disj", a, b], ["disj", c, d]])
        entries = f.conjunction([eq(app(e, j, k), f.I if j == k else f.O)
                                 for j in labels for k in labels])
        def some(p):
            for x, ty in reversed([*f.slots(*labels), (e, f.BASIS)]):
                p = exists(x, ty, p)
            return p
        conclusion = exists(s, f.SUM, exists(e, f.BASIS, ["conj", f.linear(s),
            ["conj", f.fubini(s), f.standard(s, e)]]))
        row = src["theorems"][-1]
        expected = imp(some(["conj", cover, entries]), conclusion)
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(expected, t.ops))
        # A larger label set may contain extra directions.
        row["goal"] = imp(some(entries), conclusion)
        with self.assertRaises(ValueError):
            link.plan(t, src, ["frame_from_four"])

    def test_extra_direction(self):
        e = [[int(i == j) for j in range(5)] for i in range(4)]
        v = [0, 0, 0, 0, 1]
        self.assertTrue(all(e[i][j] == (i == j) for i in range(4) for j in range(4)))
        projection = [sum(v[i] * e[i][j] for i in range(4)) for j in range(5)]
        self.assertNotEqual(v, projection)


class LorentzMetric(unittest.TestCase):
    def test_minkowski_metric(self):
        from developments import lorentz as l
        from gravity.readout import SPECS
        from developments.metric import frame_law
        p = checked("Lorentz")
        self.assertEqual(len(p.steps), 66)
        self.assertEqual(set(p.axioms), {"add_assoc", "add_comm", "add_neg", "add_zero",
                                         "dist", "mul_assoc", "mul_comm", "mul_one"})
        self.assertTrue({"reflection_involutive", "time_component", "signed_reconstruction",
                         "basis_symmetric", "lorentz_standard_frame", "gram_row"}
                        <= {r.name for r in p.steps})
        self.assertEqual((ROOT / "gravity/LorentzSyntax.lean").read_text(), SPECS["Lorentz"]())
        t, src = th.Theory(l.signature()), l.book()
        rows = {r["name"]: r for r in src["theorems"]}
        e, B = "e", "B"
        es = tuple(app(e, a) for a in l.LABELS)
        expected = forall(l.FORMS, imp(f.coordinates(e), imp(
            l.signed_rows(e, B), frame_law(B, es))))
        self.assertEqual(tp.elaborate(rows["lorentz_standard_frame"]["goal"], t.ops),
                         tp.elaborate(expected, t.ops))
        self.assertEqual(tp.elaborate(rows["lorentz_from_four"]["goal"], t.ops),
                         tp.elaborate(imp(f.finite(), l.spacetimes()), t.ops))
        # Removing the minus sign from the time entry changes the certificate.
        outer = expected
        for _ in l.FORMS:
            outer = outer[3]
        top_left = outer[2][2][1][1]
        self.assertEqual(top_left[2], l.neg(l.I))
        top_left[2] = l.I
        rows["lorentz_standard_frame"]["goal"] = expected
        with self.assertRaises(ValueError):
            link.plan(t, src, ["lorentz_from_four"])


class Vacuum(unittest.TestCase):
    def test_full_solution(self):
        from developments import vacuum as m
        from gravity.readout import SPECS
        p = checked("Vacuum")
        self.assertEqual(len(p.steps), 88)
        self.assertEqual(set(p.axioms), {"add_assoc", "add_comm", "add_neg", "add_zero",
                                         "dist", "mul_assoc", "mul_comm", "mul_one"})
        self.assertIn("Four.realize (vacuum_from_four Four.I)", bridge("Vacuum", p))
        self.assertEqual((ROOT / "gravity/VacuumSyntax.lean").read_text(), SPECS["Vacuum"]())
        t, src = th.Theory(m.signature()), m.book()
        rows = {r["name"]: r for r in src["theorems"]}
        s, e, g = "s", "e", "g"
        B = m.constant(m.pairing(s, g))
        conditions = m.conjunction(m.conditions(s, e, g))
        want = {"constant_connection": forall([("B", m.PAIR)], m.metric_connection(
                    m.constant("B"), m.GAMMA)),
                "flat_curvature": m.curvature_field(m.GAMMA, m.CURVE),
                "flat_ricci": forall([(s, m.SUM)], imp(m.linear(s),
                    m.ricci_field(s, m.CURVE, m.RICCI))),
                "constant_scalar": forall([(s, m.SUM), (g, m.GRAM)], imp(m.linear(s),
                    m.scalar_field(s, B, m.RICCI, m.FLAT))),
                "flat_spacetime": forall(m.DATA, imp(m.system(s, e),
                    imp(m.spacetime_metric(s, g), conditions))),
                "vacuum_from_four": imp(f.finite(), m.solution())}
        for name, statement in want.items():
            self.assertEqual(tp.elaborate(rows[name]["goal"], t.ops), tp.elaborate(statement, t.ops), name)

    def test_cosmological_constant(self):
        from developments import vacuum as m
        t, src = th.Theory(m.signature()), m.book()
        row = next(r for r in src["theorems"] if r["name"] == "constant_vacuum")
        def law(l):
            return forall([("B", m.PAIR)], m.field(m.constant("B"), m.RICCI,
                          m.FLAT, l, m.UNIT, m.RICCI))
        self.assertEqual(tp.elaborate(row["goal"], t.ops), tp.elaborate(law(m.FLAT), t.ops))
        row["goal"] = law(m.UNIT)
        with self.assertRaises(ValueError):
            link.plan(t, src, ["constant_vacuum"])
