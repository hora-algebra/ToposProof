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


class Squares(unittest.TestCase):
    def test_transport(self):
        from developments import transport as tr
        from prooflib import app, eq, forall, imp
        theory = th.Theory(tr.signature())
        src = tr.book()
        rows = [th.compiled_row(theory, r) for r in src["theorems"]]
        deps, _ = th.examine(theory, rows)
        self.assertEqual(deps["observation_unique"], ["KL", "mul_assoc"])
        self.assertNotIn("KL", deps["square_transport"])
        self.assertIn("square_zero", deps["square_transport"])
        self.assertNotIn("two_halves", deps["unique_curvature"])
        self.assertIn("KL", deps["unique_curvature"])
        b = checked("Transport")
        self.assertEqual(len(b.steps), 41)
        self.assertEqual(sum(len(x.data) for x in b.steps), 90032)

        # The two orders pass through the same mixed displacement c.
        # Check the curvature sign and absence of c on the right independently.
        G, P, K, a, v, c, r, j, d, e = "G", "P", "K", "a", "b", "c", "r", "j", "d", "e"
        f = tr.route(G, K, a, v, c, r, d, e, j)
        g = tr.route(G, K, v, a, c, r, e, d, j)
        du = app(P, a, v, r, j)
        dv = app(P, v, a, r, j)
        uv = app(G, a, app(G, v, r), j)
        vu = app(G, v, app(G, a, r), j)
        mixed = tr.mul(tr.mul(tr.i(d), tr.i(e)), tr.add(tr.sub(du, dv), tr.sub(uv, vu)))
        want = forall([*metric.vector_vars(a, v, c, r), (j, koszul.J), (d, tr.D), (e, tr.D)],
                      eq(tr.sub(g, f), mixed))
        for premise in reversed(tr.assumptions()):
            want = imp(premise, want)
        want = forall(tr.SECTION, want)
        row = next(x for x in src["theorems"] if x["name"] == "square_transport")
        self.assertEqual(row["goal"], want)

        # Changing the sign by interchanging the two paths must break this proof.
        conclusion = want
        while conclusion[0] in ("all", "imp"):
            conclusion = conclusion[3 if conclusion[0] == "all" else 2]
        self.assertEqual(conclusion, eq(tr.sub(g, f), mixed))
        conclusion[1] = tr.sub(f, g)
        row["goal"] = want
        with self.assertRaises(ValueError):
            link.plan(theory, src, ["square_transport"])

    def test_joint_and_successive_infinitesimals(self):
        from developments import transport
        spec = transport.signature()
        del spec["axioms"]["square_zero"]
        with self.assertRaisesRegex(ValueError, "square_zero"):
            link.plan(th.Theory(spec), transport.book(), ["square_transport"])
        from developments.sdg import sdg
        # Even with the frame sort, the scalar assumptions of the route calculation
        # are exactly the eight displayed dependencies from the SDG theory without KL.
        p = link.plan(th.Theory(transport.signature()), transport.book(), ["square_transport"])
        self.assertEqual(len(p.axioms), 8)
        self.assertLessEqual(set(p.axioms), sdg(False)["axioms"].keys())


class FiniteTrace(unittest.TestCase):
    def test_frame_independence(self):
        from developments import trace as tr
        from prooflib import forall, imp, eq
        spec, book = th.Theory(tr.signature()), tr.book()
        rows = [th.compiled_row(spec, r) for r in book["theorems"]]
        used, _ = th.examine(spec, rows)
        self.assertEqual(set(used["trace_in_four"]), {"add_comm", "add_assoc", "mul_comm"})
        self.assertEqual(used["trace_invariant"], ["mul_comm"])
        self.assertEqual(used["sum_scale"], ["dist"])
        self.assertEqual(used["trace_in_frame"], [])
        self.assertEqual(len(checked("Trace").steps), 15)
        expected = eq(tr.trace("s", "x", "p", "L"), tr.trace("s", "y", "q", "L"))
        for h in reversed((tr.four_sum("s"), tr.frame("s", "x", "p"),
                           tr.frame("s", "y", "q"), tr.linear("L", True))):
            expected = imp(h, expected)
        row = next(x for x in book["theorems"] if x["name"] == "trace_in_four")
        self.assertEqual(row["goal"], forall(
            [("s", metric.SUM), *tr.TWO, *koszul.slots(*tr.LABELS)], expected))
        # Dropping just the linearity hypothesis invalidates the derivation.
        h = row["goal"]
        while h[0] == "all":
            h = h[3]
        h[2][2][2] = h[2][2][2][2]
        with self.assertRaises(ValueError):
            link.plan(spec, book, ["trace_in_four"])
