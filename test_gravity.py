from pathlib import Path
import unittest

from developments import sdg, tangent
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

    def test_interpreted_packets(self):
        from gravity.replay import SCALAR, selected
        cases = list(selected(SCALAR))
        self.assertEqual([name for name, _, _ in cases], list(SCALAR))
        for name, src, _ in cases:
            self.assertIn(f"theorem interpreted_{name} : Law statement.goal", src)
        premises = {name: keys for name, _, (_, _, keys) in cases}
        self.assertEqual(premises["derivative_unique"], ["KL"])
        self.assertIn("KL", premises["derivative_exists"])
        self.assertIn("covers", premises["derivative_exists"])
        self.assertNotIn("KL", premises["product_rule"])
        self.assertIn("square_zero", premises["product_rule"])

    def test_generated_imports(self):
        from gravity.replay import SCALAR, TRACKS, selected
        from verify_lean import IMPORT, sources
        _, graph = sources(TRACKS)
        for name, src, _ in selected(SCALAR):
            with self.subTest(target=name):
                self.assertLessEqual(set(IMPORT.findall(src)), graph.keys())


class TangentModel(unittest.TestCase):
    def test_signature(self):
        spec = tangent.tangent()
        self.assertEqual(len(spec["operations"]), 27)
        self.assertEqual(len(spec["axioms"]), 58)
        self.assertEqual((ROOT / "gravity/TangentSyntax.lean").read_text(),
                         generate(spec, "Tangent"))

    def test_interpreted_packets(self):
        from gravity.replay import GLUING, TANGENT, TRACKS, selected
        from verify_lean import IMPORT, sources
        _, graph = sources(TRACKS)
        proofs = {}
        for name, src, (_, _, keys) in selected(TANGENT):
            proofs[name] = set(keys)
            self.assertIn("Spacetime.glued I M", src)
            self.assertEqual("Spacetime.glued_fan I M" in src, bool(GLUING & set(keys)))
            self.assertLessEqual(set(IMPORT.findall(src)), graph.keys())
        self.assertEqual(tuple(proofs), TANGENT)
        self.assertEqual(proofs["sum_exists"], {"glue2"})
        self.assertEqual(proofs["sum_unique"], {"separate2"})
        self.assertEqual(proofs["sum_assoc"] & GLUING, {"glue3", "separate2"})
        self.assertFalse(any("KL" in ks for ks in proofs.values()))
