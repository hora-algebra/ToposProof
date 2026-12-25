"""Finite dimension and indecomposability. Exact goals and exact axioms."""
import copy
from pathlib import Path
import unittest

from developments import finite as F, isomorphism, linear as L, line, primitive as P
from developments.complement import direct
from prooflib import app, eq, exists, forall, imp
from representation.finite_signature import formulas, generate
import theory as th
import toposproof as tp

V, R = L.V, L.R
GROUP = {"v_assoc", "v_comm", "v_neg", "v_sub", "v_zero"}
SOURCES = {**P.SOURCES, "pair": (isomorphism.pair, isomorphism.book)}
SCALAR = {"field", "mul_assoc", "mul_comm", "mul_one"}


def without(theory, *names):
    result = copy.copy(theory)
    result.axioms = {k: a for k, a in theory.axioms.items() if k not in names}
    return result


class Formulas(unittest.TestCase):
    def test_lean_terms(self):
        path = Path(__file__).resolve().parent / "representation/FiniteCheck.lean"
        self.assertEqual(path.read_text(), generate())
        self.assertEqual(len(formulas()), 12)

    def test_rank_two(self):
        x, a, b, v = "x", "a", "b", "v"
        fst, snd = F.fst, F.snd

        def total(c):
            inner = app("plus", "vzero", app("smul", snd(fst(c)), snd(fst(v))))
            return app("plus", inner, app("smul", snd(c), snd(v)))

        def square(s):
            return ["prod", ["prod", "One", s], s]

        want = exists(v, square(V), forall([(x, V)], exists(a, square(R), L.conj(
            eq(x, total(a)), forall([(b, square(R))], imp(eq(x, total(b)), eq(b, a)))))))
        ops = th.Theory(L.space()).ops
        self.assertEqual(tp.elaborate(F.finite_free(2), ops), tp.elaborate(want, ops))
        # Rank zero has no vectors and only the empty tuple of coordinates.
        self.assertEqual(F.combination(0, a, v), "vzero")

    def test_two_classes(self):
        c, x = "c", "x"
        choices = F.disj(F.disj(["bot"], app("iso", x, F.snd(F.fst(c)))),
                         app("iso", x, F.snd(c)))
        want = exists(c, ["prod", ["prod", "One", F.U], F.U],
                      forall([(x, F.U)], imp(app("prim", x), choices)))
        self.assertEqual(F.finite_type(2), want)


class Proofs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.theories, cls.rows = {}, {}
        for k, (spec, book) in SOURCES.items():
            t = cls.theories[k] = th.Theory(spec())
            cls.rows[k] = [th.compiled_row(t, row) for row in book()["theorems"]]

    def certificate(self, scope, name):
        return th.seal(self.theories[scope], self.rows[scope], name)

    def accept(self, scope, name, goal, axioms):
        """Exact goal, exact axioms and rejection after deleting any one of them."""
        t, cert = self.theories[scope], self.certificate(scope, name)
        report, core = th.verify(t, cert)
        self.assertEqual(report["goal"], tp.elaborate(goal, t.ops))
        self.assertEqual(set(cert["assumptions"]), set(axioms))
        tp.replay(core)
        th.verify(without(t, *(set(t.axioms) - set(axioms))), cert)
        for k in axioms:
            with self.subTest(k=k), self.assertRaisesRegex(ValueError, "reference " + k):
                th.verify(without(t, k), cert)
        return cert

    def reject(self, scope, cert, change):
        altered = copy.deepcopy(cert)
        change(altered["theorems"][-1]["goal"])
        with self.assertRaises(ValueError):
            th.verify(self.theories[scope], altered)

    def test_complements(self):
        p, q, x = "P", "Q", "x"

        def zero(s):
            return forall([(x, V)], imp(app(s, x), eq(x, "vzero")))

        def everything(s):
            return forall([(x, V)], app(s, x))

        comp = forall([(p, L.PRED), (q, L.PRED)], imp(L.closed(p), imp(direct(p, q), F.disj(
            L.conj(zero(p), everything(q)), L.conj(everything(p), zero(q))))))
        prim, linear = F.primitive(), GROUP | {"scale_sum"}
        self.accept("space", "primitive_to_complements", imp(prim, comp),
                    {"describe", "scale_sum", "v_assoc", "v_comm", "v_zero"})
        self.accept("space", "complements_to_primitive", imp(comp, prim), linear)
        cert = self.accept("space", "primitive_iff_complements", eq(prim, comp),
                           linear | {"describe"})

        def drop_idempotence(goal):
            hyps = goal[1][2][1]
            self.assertEqual(hyps[0], "conj")
            hyps[2] = ["top"]

        def drop_uniqueness(goal):
            pair = goal[2][2][2][2][1]
            self.assertEqual((pair[2][0], pair[2][2][0]), ("conj", "all"))
            pair[2][2] = ["top"]

        self.reject("space", cert, drop_idempotence)
        self.reject("space", cert, drop_uniqueness)

    def test_description_is_only_for_the_projection(self):
        t = without(self.theories["space"], "describe")
        for name in ("projection_case", "idempotent_complement", "complements_to_primitive",
                     "free_one_indecomposable"):
            th.verify(t, self.certificate("space", name))
        for name in ("primitive_to_complements", "primitive_iff_complements"):
            with self.assertRaisesRegex(ValueError, "reference describe"):
                th.verify(t, self.certificate("space", name))

    def test_rank_one(self):
        cert = self.accept("space", "free_one_indecomposable",
                           imp(F.finite_free(1), F.indecomposable()),
                           GROUP | SCALAR | {"action", "add_zero", "nontrivial", "scale_sum",
                                             "sum_scale", "unit"})

        def drop_unique_coordinates(goal):
            body = goal[1][2][2][2]
            self.assertEqual((body[0], body[2][0]), ("conj", "all"))
            body[2] = ["top"]

        self.reject("space", cert, drop_unique_coordinates)

    def test_scalar_line(self):
        ring = {"add_assoc", "add_neg", "add_zero", "dist"}
        self.accept("line", "line_nonzero", F.nonzero(F.LINE), {"nontrivial"})
        self.accept("line", "line_primitive", F.primitive(F.LINE), ring | SCALAR)
        self.accept("line", "line_indecomposable", F.indecomposable(F.LINE),
                    ring | SCALAR | {"nontrivial"})
        self.accept("line", "line_free", F.finite_free(1, F.LINE),
                    {"add_zero", "mul_comm", "mul_one"})

    def test_line_is_an_instance(self):
        """The formulas and the rank-one theorem specialize along the interpretation."""
        src, dst = th.Theory(L.space()), self.theories["line"]
        model = th.Interpretation(src, dst, line.as_space())
        for f in (F.primitive, F.nonzero, F.indecomposable):
            self.assertEqual(model.term(tp.elaborate(f(), src.ops)),
                             tp.elaborate(f(F.LINE), dst.ops))
        cert = self.certificate("space", "free_one_indecomposable")
        report, _ = th.verify(dst, model.translate(cert))
        goal = imp(F.finite_free(1, F.LINE), F.indecomposable(F.LINE))
        self.assertEqual(report["goal"], tp.elaborate(goal, dst.ops))

    def test_isomorphism(self):
        self.accept("pair", "iso_refl", F.isomorphic(F.FIRST, F.FIRST), set())
        self.accept("pair", "iso_symm", imp(F.isomorphic(), F.isomorphic(F.SECOND, F.FIRST)),
                    set())
        laws = {s + k for s in "vw" for k in ("_assoc", "_neg", "_zero")}
        for name, prop in (("iso_primitive", F.primitive),
                           ("iso_indecomposable", F.indecomposable)):
            goal = imp(F.isomorphic(), eq(prop(F.FIRST), prop(F.SECOND)))
            cert = self.accept("pair", name, goal, laws)

        def drop_inverse(goal):
            pair = goal[1][2][2]
            self.assertEqual((pair[0], pair[2][0]), ("conj", "conj"))
            pair[2][2] = ["top"]

        self.reject("pair", cert, drop_inverse)

    def test_no_classical_axiom(self):
        for t in self.theories.values():
            self.assertFalse({"em", "choice"} & set(t.axioms))
        extra = set(self.theories["space"].axioms) - set(L.space()["axioms"])
        self.assertEqual(extra, {"describe"})


if __name__ == "__main__":
    unittest.main()
