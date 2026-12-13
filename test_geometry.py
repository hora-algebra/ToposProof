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

    def test_contractions(self):
        from developments import contraction as c
        from prooflib import app, eq, forall, imp, lam, subst
        spec, book = th.Theory(c.signature()), c.book()
        rows = {r["name"]: r["goal"] for r in book["theorems"]}
        deps, _ = th.examine(spec, [th.compiled_row(spec, r) for r in book["theorems"]])
        for key in ("ricci_components", "ricci_forced", "scalar_components", "scalar_forced"):
            self.assertEqual(deps[key], [])
        for key in ("unique_ricci", "unique_scalar"):
            self.assertEqual(deps[key], ["mul_comm"])
            p = rows[key]
            while p[0] in ("all", "imp"):
                p = p[3 if p[0] == "all" else 2]
            self.assertEqual(p[0], "ex")
            self.assertEqual(p[3][0], "conj")
            only = p[3][2]
            self.assertEqual(only[:1] + only[2:3], ["all", p[2]])
            self.assertEqual(only[3][1], subst(p[3][1], p[1], only[1]))
            self.assertEqual(only[3][2], eq(only[1], p[1]))
        s, e, C, v, w, T, h = "s", "e", "C", "v", "w", "T", "h"
        # ∑_a R^a_{v a w} and ∑_m ∑_n h^{mn} T_{mn}.
        target = app(s, lam("a", koszul.J, app(C, app(e, "a"), w, v, "a")))
        actual = app(c.ricci(s, e, c.projections(), C), v, w)
        self.assertEqual(rows["ricci_components"], forall([
            (s, metric.SUM), (e, c.BASIS), (C, c.RATE), *metric.vector_vars(v, w)],
            eq(actual, target)))
        expected = app(s, lam("row", koszul.J, app(s, app(c.weighted(e, h, T), "row"))))
        actual = c.scalar(s, e, c.projections(), metric.matrix_product(s, h), T)
        self.assertEqual(rows["scalar_components"], forall([
            (s, metric.SUM), (e, c.BASIS), (h, koszul.GRAM), (T, metric.PAIR)],
            imp(c.fubini(s), imp(metric.symmetric(h), eq(actual, expected)))))
        self.assertEqual(len(checked("Contraction").steps), 16)
        # Interchange the two input slots while retaining the proof.
        changed = rows["ricci_components"]
        for _ in range(5):
            changed = changed[3]
        changed[2] = app(s, lam("a", koszul.J, app(C, app(e, "a"), v, w, "a")))
        with self.assertRaises(ValueError):
            link.plan(spec, book, ["ricci_components"])


class ConnectionPaths(unittest.TestCase):
    def test_without_supplied_jet(self):
        from developments import directions as d
        from prooflib import app, eq, forall, imp
        theory, src = th.Theory(d.signature()), d.book()
        rows = [th.compiled_row(theory, r) for r in src["theorems"]]
        deps, edges = th.examine(theory, rows)
        self.assertEqual(deps["shift_direction"], [])
        self.assertNotIn("KL", deps["shift_vector"])
        self.assertEqual(deps["unique_rate"], ["KL"])
        self.assertEqual(deps["rate_torsion_free"], ["KL"])
        self.assertIn("describe", deps["connection_jet"])
        self.assertEqual(set(edges["curvature_from_paths"]),
                         {"connection_jet", "shift_direction", "shift_vector", "unique_curvature"})
        book = checked("Directions")
        self.assertEqual(len(book.steps), 50)
        targets = {row["name"]: row["goal"] for row in src["theorems"]}
        result = targets["unique_curvature"]
        for _ in d.SECTION:
            result = result[3]
        for _ in d.tr.assumptions():
            result = result[2]
        self.assertEqual(targets["curvature_from_paths"], forall(d.RAYS, imp(
            eq(app("inc", "o"), d.O), imp(d.based("o", "G", "K"),
                imp(d.bilinear_along("K"), result)))))
        for bad in ("describe", "KL", "square_zero"):
            spec = d.signature()
            del spec["axioms"][bad]
            with self.assertRaisesRegex(ValueError, bad):
                link.plan(th.Theory(spec), src, ["curvature_from_paths"])


class Differential(unittest.TestCase):
    def test_chart_linearity(self):
        from developments import differential as d
        from prooflib import app, eq, exists, forall, imp
        theory, src = th.Theory(d.signature()), d.book()
        rows = [th.compiled_row(theory, r) for r in src["theorems"]]
        deps, edges = th.examine(theory, rows)
        self.assertEqual(deps["differential_unique"], ["KL"])
        self.assertNotIn("KL", deps["chart_extends"])
        self.assertIn("square_zero", deps["diagonal_sum"])
        self.assertIn("covers", deps["linear_differential"])
        self.assertIn("chart_extends", edges["chart_differential"])
        self.assertIn("linear_differential", edges["chart_differential"])
        self.assertEqual(len(checked("Differential").steps), 26)
        result = src["theorems"][-1]
        H = d.chart_ray("f", "x")
        a = app("f", "x")
        def expansion(p):
            return d.rays(H, a, p)
        expected = forall([("f", d.COV), ("x", d.V)], exists("p", d.COV, [
            "conj", ["conj", expansion("p"), d.linear("p")],
            forall([("q", d.COV)], imp(expansion("q"), eq("q", "p")))]))
        self.assertEqual(result["goal"], expected)
        # An arbitrary ray with no joint extension is not an input to this proof.
        fact = next(r for r in src["theorems"] if r["name"] == "linear_differential")
        p = fact["goal"]
        for _ in range(4):
            p = p[3]
        self.assertEqual(p[2][2][1], d.extends("o", "H"))
        p[2][2] = p[2][2][2]
        with self.assertRaises(ValueError):
            link.plan(theory, src, ["linear_differential"])


class CommutingDerivatives(unittest.TestCase):
    def test_second_order(self):
        from developments import partial as p
        from prooflib import app, eq, forall, imp
        theory, src = th.Theory(p.signature()), p.book()
        rows = [th.compiled_row(theory, r) for r in src["theorems"]]
        deps, edges = th.examine(theory, rows)
        self.assertIn("describe", deps["coordinate_operator"])
        self.assertNotIn("describe", deps["partial_commutes"])
        self.assertNotIn("square_zero", deps["partial_commutes"])
        self.assertIn("square_zero", deps["partial_product"])
        self.assertEqual(set(edges["partial_commutes"]),
                         {"advance_commutes", "cell_unique", "partial_cell"})
        self.assertEqual(len(checked("Partial").steps), 46)
        result = next(x for x in src["theorems"] if x["name"] == "partial_commutes")
        L, f, u, v = "L", "f", "u", "v"
        lhs = app(L, u, app(L, v, f))
        rhs = app(L, v, app(L, u, f))
        self.assertEqual(result["goal"], forall([(L, p.DIFF)], imp(p.expansion(L),
            forall([(f, p.COV), *p.vector_vars(u, v)], eq(lhs, rhs)))))
        # The same proof cannot compare a mixed derivative with a repeated one.
        rhs[2] = app(L, v, f)
        result["goal"] = forall([(L, p.DIFF)], imp(p.expansion(L),
            forall([(f, p.COV), *p.vector_vars(u, v)], eq(lhs, rhs))))
        with self.assertRaises(ValueError):
            link.plan(theory, src, ["partial_commutes"])


class ConnectionJet(unittest.TestCase):
    def test_trilinearity(self):
        from developments import connection as c
        from prooflib import eq, forall, free, imp
        theory, src = th.Theory(c.signature()), c.book()
        rows = {r["name"]: r["goal"] for r in src["theorems"]}
        self.assertEqual(len(checked("Connection").steps), 32)
        target = c.multilinear("P", 3)
        for condition in reversed([eq(c.i("o"), c.O), c.first_order("G", "P", "K"),
                                   c.joint("o", "K"), c.bilinear_along("K")]):
            target = imp(condition, target)
        goal = forall([("o", c.D), *c.SECTION], target)
        self.assertEqual(tp.elaborate(rows["rate_trilinear"], theory.ops),
                         tp.elaborate(goal, theory.ops))
        # u, v, r and F were also binder names in the square extension formula.
        for v in ("u", "v", "r", "F"):
            self.assertIn(v, free(c.df.extends("o", v)))
        self.assertLessEqual(free(rows["field_joint"]), set(theory.ops))


class MeasuredTensor(unittest.TestCase):
    def test_trilinear_and_observed(self):
        from developments import connection, observed as ob, tensorial
        from prooflib import app, eq, exists, forall, imp
        self.assertEqual(set(checked("Tensor").axioms),
                         {"add_assoc", "add_comm", "add_neg", "add_zero", "dist"})
        p = checked("Observed")
        self.assertEqual(len(p.steps), 83)
        need = {s.name for s in p.steps}
        self.assertLessEqual({"unique_rate", "square_transport", "observation_unique",
                              "rate_trilinear", "linear_differential", "field_joint",
                              "computed_tensor", "curvature_trilinear"}, need)
        self.assertFalse({"two_halves", "monic"} & set(p.axioms))
        F, x, T, C = "F", "x", "T", "C"
        def observation(t):
            return ob.measures(app(F, x), connection.along(F, x), t)
        only = forall([(T, ob.RATE)], imp(observation(T), eq(T, C)))
        clause = exists(C, ob.RATE, ["conj", ["conj", ob.multilinear(C, 3),
                                                observation(C)], only])
        expected = forall([(F, connection.FIELD), (x, koszul.V)],
                          imp(connection.field_bilinear(F), clause))
        rows = {r["name"]: r["goal"] for r in ob.book()["theorems"]}
        ops = th.Theory(ob.signature()).ops
        self.assertEqual(tp.elaborate(rows["chart_curvature"], ops), tp.elaborate(expected, ops))
        args = list(tensorial.DATA)
        direct = forall(args, imp(ob.multilinear("G", 2), imp(ob.multilinear("P", 3),
            imp(ob.formula("G", "P", C), ob.multilinear(C, 3)))))
        self.assertEqual(tp.elaborate(rows["curvature_trilinear"], ops), tp.elaborate(direct, ops))

    def test_contraction_operators(self):
        from developments import ricci as ri, contraction as c
        from prooflib import free
        self.assertIn("u", free(c.ricci_operator("C", "u", "v")))
        self.assertIn("k", free(c.covector("e", "T", "k")))
        p = checked("Ricci")
        self.assertEqual(len(p.steps), 34)
        self.assertEqual(set(p.axioms), {"add_assoc", "add_comm", "dist", "mul_assoc", "mul_comm"})
        self.assertLessEqual({"trace_invariant", "four_fubini", "matrix_linear", "ricci_bilinear",
                              "raise_linear", "ricci_endomorphism", "unique_scalar", "unique_ricci"},
                             {s.name for s in p.steps})
        f = ri.book()["theorems"][-1]["goal"]
        for _ in range(8):
            self.assertEqual(f[0], "all")
            f = f[3]
        conditions = [ri.four_sum("s"), ri.frame("s", "e", c.projections()),
                      ri.multilinear("C", 3), ri.perfect("s", "g")]
        for h in conditions:
            self.assertEqual(f[:2], ["imp", h])
            f = f[2]
        self.assertEqual(f[0], "conj")
        self.assertEqual(f[1][:3], ["ex", "A", ri.PAIR])
        self.assertEqual(f[2][:3], ["all", "T", ri.PAIR])
        self.assertEqual(f[2][3][:2], ["imp", c.ricci_law("s", "C", "T")])
        self.assertEqual(f[2][3][2][:3], ["ex", "r", ri.R])


class BilinearExtension(unittest.TestCase):
    def test_uniqueness(self):
        from developments import extension as ex
        from prooflib import eq, exists, forall, imp
        p = checked("Extension")
        self.assertEqual(set(p.axioms), {"mul_comm", "mul_assoc", "dist"})
        s, e, C, G, B = "s", "e", "C", "G", "B"
        statement = exists(B, ex.GAMMA, ["conj", ex.represents(e, C, B),
            forall([(G, ex.GAMMA)], imp(ex.represents(e, C, G), eq(G, B)))])
        expected = forall([(s, ex.SUM), (e, ex.BASIS), (C, ex.CONNECTION)],
                          imp(ex.linear(s), imp(ex.standard(s, e), statement)))
        self.assertEqual(ex.book()["theorems"][-1]["goal"], expected)
        self.assertIn("bilinear_determined", {s.name for s in p.steps})
        self.assertEqual(ex.standard(s, e)[1], ex.kronecker(s, e))
        self.assertEqual(ex.standard(s, e)[2], ex.frame(s, e, ex.projections()))

    def test_unique_bilinear_lc(self):
        from developments import levi as l
        from prooflib import eq, forall, imp
        p = checked("Levi")
        self.assertLessEqual({"levi_civita_from_paths", "bilinear_determined", "lc_from_paths",
                              "lc_torsion_free", "torsion_on_vectors"}, {s.name for s in p.steps})
        self.assertEqual(len(p.steps), 53)
        s, e, g, family, o, G = "s", "e", "g", "family", "o", "G"
        rows = {r["name"]: r["goal"] for r in l.book()["theorems"]}
        expected = l.measured_unique(s, e, g, family)
        for h in reversed([l.linear(s), l.standard(s, e), eq(l.i(o), l.O),
                           l.through(g, family, o), l.perfect(s, g), l.symmetric_variation(family)]):
            expected = imp(h, expected)
        self.assertEqual(rows["lc_from_paths"], forall([(o, l.D), *l.LOCAL], expected))
        from developments.directions import torsion_free
        t = forall([*l.LOCAL, (G, l.GAMMA)], imp(l.standard(s, e),
                   imp(l.measured(s, e, g, family, G), torsion_free(G))))
        ops = th.Theory(l.signature()).ops
        self.assertEqual(tp.elaborate(rows["lc_torsion_free"], ops), tp.elaborate(t, ops))


class LeviCivitaField(unittest.TestCase):
    def test_section(self):
        from developments import chart, connection
        from prooflib import app, forall, imp
        from developments.directions import torsion_free
        bundle = checked("Chart")
        self.assertEqual(len(bundle.steps), 65)
        self.assertIn("describe_connection", bundle.axioms)
        self.assertIn("description_valid (.arr (.atom 1) (.atom 2))", bridge("Chart", bundle))
        theory, src = th.Theory(chart.signature()), chart.book()
        rows = {r["name"]: r["goal"] for r in src["theorems"]}
        s, e, g, F, x = "s", "e", "g", "F", "x"
        frame = chart.standard(s, e)
        perfect = chart.perfect_field(s, g)
        # No chosen inverse field, derivative or connection enters the statement.
        expected = forall(chart.CHART, imp(chart.linear(s), imp(frame,
            imp(perfect, chart.unique_field(s, e, g)))))
        self.assertEqual(rows["levi_civita_field"], expected)
        scope = [*chart.CHART, (F, chart.FIELD)]
        lc = chart.lc(s, e, g, F)
        linear = forall(scope, imp(lc, connection.field_bilinear(F)))
        torsion = forall(scope, imp(frame, imp(lc, forall([(x, chart.V)],
            torsion_free(app(F, x))))))
        for key, goal in (("field_linearity", linear), ("field_torsion", torsion)):
            self.assertEqual(tp.elaborate(rows[key], theory.ops), tp.elaborate(goal, theory.ops))
        drop = chart.signature()
        del drop["axioms"]["describe_connection"]
        with self.assertRaisesRegex(ValueError, "describe_connection"):
            link.plan(th.Theory(drop), src, ["levi_civita_field"])
