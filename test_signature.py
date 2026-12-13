from pathlib import Path
import unittest

from developments.linear import space
from representation.signature import generate


class VectorSignature(unittest.TestCase):
    def test_lean_input(self):
        root = Path(__file__).resolve().parent
        text = (root / "representation/Signature.lean").read_text()
        self.assertEqual(text, generate())
        self.assertEqual(len(space()["axioms"]), 19)
        for name in space()["axioms"]:
            self.assertIn(f"def law_{name} : Form ctx", text)
