"""Internal complement tests. Existence, uniqueness and linearity are separate."""
import copy
import unittest

from developments import complement as C
from developments.description import description
from developments.linear import closed
from prooflib import eq, exists, forall, imp
import theory as th
import toposproof as tp
import wire


class Complement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.t = th.Theory(C.theory())
        cls.book = C.book()
        cls.cert = th.compile_book(cls.t, cls.book)

    def test_in_context(self):
        p, q, f = "P", "Q", "r"
        statement = forall([(p, C.PRED)], imp(closed(p),
            eq(exists(f, C.END, C.retract(p, f)), exists(q, C.PRED, C.direct(p, q)))))
        report, core = th.verify(self.t, self.cert)
        self.assertEqual(report["goal"], tp.elaborate(statement, self.t.ops))
        self.assertEqual(set(self.cert["assumptions"]),
                         {"scale_sum", "v_assoc", "v_comm", "v_neg", "v_sub", "v_zero", "describe"})
        self.assertEqual(report["dependencies"]["projection_exists"], ["describe"])
        tp.replay(core)

    def test_where_description_is_used(self):
        t = th.Theory(C.theory(False))
        with self.assertRaisesRegex(ValueError, "reference describe"):
            th.verify(t, self.cert)
        rows = [th.compiled_row(self.t, row) for row in self.book["theorems"]]
        for k in ("kernel_complement", "projection_functional", "select_unique",
                  "selected_retraction"):
            th.verify(t, th.seal(self.t, rows, k))
        wrong = C.theory()
        wrong["axioms"]["describe"][3][1][2] = ["top"]
        with self.assertRaisesRegex(ValueError, "assumption mismatch"):
            th.verify(th.Theory(wrong), self.cert)

    def test_discharge(self):
        pkt, manifest = wire.from_theory(self.t, self.cert)
        data = wire.encode(pkt, manifest["sorts"])
        self.assertEqual(manifest["sorts"], ["R", "V"])
        self.assertEqual(pkt.premises[-1], tp.elaborate(description(C.V, C.V), ()))
        hints = wire.matching_descriptions(wire.decode(data).premises)
        self.assertEqual(hints, [(["atom", "s1"], ["atom", "s1"])])
        self.assertIn("withDescriptions accepted", wire.lean(data, "Test", True))

    def test_drop_uniqueness(self):
        altered = copy.deepcopy(self.cert)
        goal = altered["theorems"][-1]["goal"]
        direct = goal[2][2][2][2]
        self.assertEqual(direct[2][2][0], "all")
        direct[2][2] = ["top"]
        with self.assertRaises(ValueError):
            th.verify(self.t, altered)
