from pathlib import Path
import unittest

from developments import sdg
from gravity.signature import generate
import theory as th
import wire

ROOT = Path(__file__).resolve().parent


class ScalarModel(unittest.TestCase):
    def test_signature(self):
        spec = sdg.sdg()
        self.assertEqual(len(spec["axioms"]), 12)
        self.assertEqual((ROOT / "gravity/ScalarSyntax.lean").read_text(),
                         generate(spec, "Scalar"))
        self.assertNotEqual(generate(sdg.sdg(False), "Scalar"), generate(spec, "Scalar"))

    def test_cancellation(self):
        t = th.Theory(sdg.sdg())
        packet, info = wire.from_theory(t, th.compile_book(t, sdg.book(), "KL_cancel"))
        data = wire.encode(packet, info["sorts"])
        self.assertEqual(info["premises"], ["dist", "add_zero", "add_neg", "add_assoc", "KL"])
        self.assertEqual(data, (ROOT / "certificates/kl.tpw").read_bytes())
        self.assertEqual(wire.lean(data, "ReplayKL") + "\n",
                         (ROOT / "metatheory/ReplayKL.lean").read_text())
