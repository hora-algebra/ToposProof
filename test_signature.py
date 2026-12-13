from pathlib import Path
import unittest

from developments.linear import space
from representation.signature import application, generate


class VectorSignature(unittest.TestCase):
    def test_lean_input(self):
        root = Path(__file__).resolve().parent
        text = (root / "representation/Signature.lean").read_text()
        self.assertEqual(text, generate())
        self.assertEqual(len(space()["axioms"]), 19)
        for name in space()["axioms"]:
            self.assertIn(f"def law_{name} : Form ctx", text)

    def test_complement_statement(self):
        root = Path(__file__).resolve().parent
        self.assertEqual((root / "representation/Criterion.lean").read_text(), application())

    def test_line_packet(self):
        import wire
        from metatheory.replay import packet
        from contextlib import redirect_stdout
        from io import StringIO
        root = Path(__file__).resolve().parent
        with redirect_stdout(StringIO()):
            data = packet("ScalarLine")
        self.assertEqual(data, (root / "certificates/line.tpw").read_bytes())
        self.assertEqual(wire.lean(data, "ScalarLine") + "\n",
                         (root / "representation/ScalarLine.lean").read_text())
