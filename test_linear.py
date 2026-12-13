"""Check the interpreted statement and the exact premises of the internal proof."""
import copy
import unittest

from developments import linear as L
from developments import splitting as S
from prooflib import app, eq, forall, imp
import theory as th
import toposproof as tp

V, Z, vs = S.V, S.Z, S.vs


class Splitting(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.t = th.Theory(L.space())
        cls.cert = th.compile_book(cls.t, L.book())

    def test_decomposition(self):
        e, k, v, w = "e", "k", "v", "w"
        ev, total = app(e, v), S.plus(k, w)
        left = forall(vs(v), L.conj(
            L.conj(eq(app(e, S.minus(v, ev)), Z), L.image(e, ev)),
            eq(S.plus(S.minus(v, ev), ev), v)))
        right = forall(vs(k, w), imp(eq(app(e, k), Z), imp(L.image(e, w), L.conj(
            eq(S.minus(total, app(e, total)), k), eq(app(e, total), w)))))
        subspaces = L.conj(L.closed(L.kernels(e)), L.closed(L.images(e)))
        basic = L.space()["axioms"]
        maps = L.conj(L.linear(L.residual(e)), L.conj(
            forall(vs("a", "b", "c", "d"), eq(
                S.plus(S.plus("a", "b"), S.plus("c", "d")),
                S.plus(S.plus("a", "c"), S.plus("b", "d")))), basic["scale_sum"]))
        result = L.conj(L.conj(subspaces, maps), L.conj(left, right))
        want = forall([(e, S.END)], imp(L.linear(e), imp(S.idem(e), result)))
        report, core = th.verify(self.t, self.cert)
        self.assertEqual(report["goal"], tp.elaborate(want, self.t.ops))
        tp.replay(core)

    def test_minimal_dependencies(self):
        needed = {"scale_sum", "v_assoc", "v_comm", "v_neg", "v_sub", "v_zero"}
        self.assertEqual(set(self.cert["assumptions"]), needed)
        th.verify(th.Theory(L.space(False)), self.cert)
        spec = L.space()
        spec["axioms"] = {k: spec["axioms"][k] for k in needed}
        th.verify(th.Theory(spec), self.cert)
        for k in needed:
            weaker = copy.deepcopy(spec)
            del weaker["axioms"][k]
            with self.subTest(k=k), self.assertRaisesRegex(ValueError, "reference " + k):
                th.verify(th.Theory(weaker), self.cert)

    def test_same_additive_proof(self):
        rows = {row["name"]: row for row in L.book()["theorems"]}
        self.assertEqual(rows["split"], S.book()["theorems"][0])
        t = th.Theory(S.small())
        cert = th.compile_book(t, S.book())
        self.assertEqual(len(cert["assumptions"]), 4)
        # Replace idempotence with truth, retaining the same derivation.
        goal = cert["theorems"][0]["goal"]
        self.assertEqual(goal[2][2][2][1][0], "all")
        goal[2][2][2][1] = ["top"]
        with self.assertRaises(ValueError):
            th.verify(t, cert)

    def test_arbitrary_endomorphisms(self):
        for name, prop in (("kernel_closed", L.kernels), ("image_closed", L.images)):
            report, _ = th.verify(self.t, th.compile_book(self.t, L.book(), name))
            goal = forall([("f", S.END)], imp(L.linear("f"), L.closed(prop("f"))))
            self.assertEqual(report["goal"], tp.elaborate(goal, self.t.ops))
