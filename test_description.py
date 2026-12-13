"""An accepted total functional relation needs no extra topos law."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from developments.description import description
from prooflib import atom
import toposproof as tp
import wire

ROOT = Path(__file__).resolve().parent


def packet():
    desc = tp.elaborate(description(atom("A"), atom("B")), ())
    wrong = tp.elaborate(description(atom("B"), atom("A")), ())
    # Weaken the uniqueness condition to truth. Discharging this would be choice.
    wrong[2][1][2] = ["top"]
    return wire.encode(wire.Packet([], [desc, wrong], desc, ["hyp", 0]), ["A", "B"])


def example():
    s = wire.lean(packet(), "DescriptionExample", True)
    return s + """

namespace DescriptionExample
open ToposProof ToposProof.Wire

-- Even a forged extra hint cannot discharge the unrestricted choice formula.
example : (remaining [(.atom 0, .atom 1), (.atom 1, .atom 0)] statement.premises) =
    statement.premises.tail := by rfl

end DescriptionExample
"""


class Description(unittest.TestCase):
    def test_exact_syntax(self):
        hints = wire.matching_descriptions(wire.decode(packet()).premises)
        self.assertEqual(hints, [(atom("s0"), atom("s1"))])
        self.assertEqual(wire.matching_descriptions([["top"], ["all", "Prop", ["top"]]]), [])

    def test_examples(self):
        self.assertEqual((ROOT / "metatheory/DescriptionExample.lean").read_text(), example())

    def test_lean_cli(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp, "proof.tpw")
            src.write_bytes(packet())
            args = [sys.executable, "-I", "-S", "-B", str(ROOT / "wire.py"), "lean",
                    str(src), "--namespace", "Example"]
            for discharge in (False, True):
                cmd = args + (["--discharge-descriptions"] if discharge else [])
                out = subprocess.check_output(cmd, cwd=tmp, text=True)
                self.assertEqual(out, wire.lean(packet(), "Example", discharge) + "\n")
                self.assertEqual("theorem reduced" in out, discharge)
