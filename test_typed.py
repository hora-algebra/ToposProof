from pathlib import Path
import unittest

from test_wire import pure_wires, invalid_wires
import typed

ROOT = Path(__file__).resolve().parent


class Typed(unittest.TestCase):
    def test_exact_bytes(self):
        data = list(pure_wires()) + [f.read_bytes() for f in (ROOT / "certificates").glob("*.tpw")]
        for bs in data:
            source = typed.Writer().render(bs, "Checked")
            self.assertIn(f"def bytes : Bytes := {list(bs)}\n", source)
            self.assertIn("def checkedProof : Witness statement bytes", source)
            self.assertNotIn("sorry", source)
            self.assertNotIn("axiom ", source)
            self.assertNotIn("native_decide", source)

    def test_reject(self):
        for bad in invalid_wires():
            with self.assertRaises(ValueError):
                typed.Writer().render(bytes(bad), "Malformed")
        with self.assertRaises(ValueError):
            typed.Writer().render(next(pure_wires()), "X\nend X")
