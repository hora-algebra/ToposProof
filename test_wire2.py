"""TPW/2 canonical numbers, scope boundaries and independent statement checks."""
import copy
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from frontend.compiler import compile_module
from frontend.expectation import read
from test_wire import pure_cases
import wire
import wire2

ROOT = Path(__file__).resolve().parent
EXAMPLES = ROOT / "examples"


class Numbers(unittest.TestCase):
    def test_endpoints(self):
        cases = [(0, [0]), (127, [127]), (128, [128, 1]), (254, [254, 1]),
                 (255, [255, 1]), (256, [128, 2]), (16383, [255, 127]),
                 (16384, [128, 128, 1])]
        for n, expected in cases:
            self.assertEqual(wire2.pack([n]), bytes(expected))
        ns = [*range(65537), 2**4096 + 257]
        self.assertEqual(wire2.unpack(wire2.pack(ns)), ns)

    def test_invalid_numbers(self):
        for n in (-1, 1.0, True, "1"):
            with self.assertRaises(ValueError):
                wire2.pack([n])
        for bad in ([128], [255], [0, 128, 128], [128, 0], [255, 0], [1, 128, 255, 0]):
            with self.assertRaises(ValueError):
                wire2.unpack(bytes(bad))

    def test_scoped(self):
        for n in (0, 127, 128, 254, 255, 256, 16383, 16384):
            v = ["var", n]
            p = wire.Packet(["Prop"]*(n+1), [["top"]]*n + [v], v, ["hyp", n])
            data = wire2.encode(p, [])
            self.assertEqual(wire2.decode(data, []), p)
            if n < 255:
                self.assertEqual(wire.decode(wire.encode(p, [])), p)
            else:
                with self.assertRaises(ValueError):
                    wire.encode(p, [])
            sorts = ["s"+str(i) for i in range(n+1)]
            a = wire.Packet([["atom", sorts[-1]]], [], ["top"], ["truth"])
            encoded = wire2.encode(a, sorts)
            self.assertEqual(wire2.decode(encoded, sorts), a)
            with self.assertRaises(ValueError):
                wire2.decode(encoded, sorts[:-1])
            if n <= 255:
                self.assertEqual(wire.decode(wire.encode(a, sorts)), a)
            else:
                with self.assertRaises(ValueError):
                    wire.encode(a, sorts)

    def test_bad_indices_and_counts(self):
        for bad in (
            [1, 2, 0, 0, 256, 1],       # variable
            [0, 1, 2, 2, 0, 256],       # hypothesis
            [2**1024, 2],               # truncated, untrusted count
            [0, 0, 2, 23],              # unknown rule
            [0, 0, 13, 0, 256, 2, 11, 1],  # undeclared sort
        ):
            with self.assertRaises(ValueError):
                wire2.decode(wire2.pack([84, 80, 2, 0, *bad]), [])

    def test_all_core_cases(self):
        for c in pure_cases():
            packet, meta = wire.from_core(c)
            sorts = meta["sorts"]
            self.assertEqual(wire2.decode(wire2.encode(packet, sorts), sorts), packet)
            self.assertEqual(wire2.unpack(wire2.encode(packet, sorts))[4:],
                             list(wire.encode(packet, sorts)[3:]))


class Pinned(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.expected, cls.labels = read(EXAMPLES / "expected/Local.tp")
        cls.result = compile_module(EXAMPLES / "source/Local.tp")
        cls.data = wire2.build(cls.result)

    def test_local_and_sdg(self):
        for name in ("Disk", "Local"):
            expected, _ = read(EXAMPLES / "expected" / (name + ".tp"))
            result = compile_module(EXAMPLES / "source" / (name + ".tp"))
            p = wire2.verify(wire2.build(result), expected)
            self.assertEqual(p, result.packet()[0])
        self.assertEqual(self.labels[self.expected.target], "Local.diagonal")
        self.assertEqual(self.result.packet()[0].proof[0], "unpack")

    def test_framing(self):
        for i in range(len(self.data)):
            with self.assertRaises(ValueError):
                wire2.verify(self.data[:i], self.expected)
        for extra in (b"\0", b"\x80", self.data):
            with self.assertRaises(ValueError):
                wire2.verify(self.data + extra, self.expected)
        words = wire2.unpack(self.data)
        for i in (0, 1, 2, 3, 4, len(words)-1):
            with self.assertRaises(ValueError):
                wire2.verify(wire2.pack(words[:i]+[words[i]+1]+words[i+1:]), self.expected)
        with self.assertRaises(ValueError):
            wire2.verify(self.result.binary(), self.expected)
        with self.assertRaises(ValueError):
            wire.decode(self.data)

    def test_simultaneous_change(self):
        # A different but provable goal with the same theory, name and axiom list.
        p = copy.deepcopy(self.result.packet()[0])
        key = self.expected.key()
        p.goal, p.proof = p.premises[0], ["hyp", 0]
        changed = wire2.encode(p, self.expected.theory.sorts, key)
        self.assertEqual(wire2.decode(changed, self.expected.theory.sorts, key), p)
        with self.assertRaisesRegex(ValueError, "wrong sequent"):
            wire2.verify(changed, self.expected)
        with self.assertRaisesRegex(ValueError, "wrong sequent"):
            wire2.lean(changed, self.expected)

    def test_unannounced_premise(self):
        p = copy.deepcopy(self.result.packet()[0])
        p.premises.append(p.goal)
        p.proof = ["hyp", 1]
        changed = wire2.encode(p, self.expected.theory.sorts, self.expected.key())
        with self.assertRaisesRegex(ValueError, "wrong sequent"):
            wire2.verify(changed, self.expected)

    def test_separate_declarations(self):
        template = (EXAMPLES / "expected/Local.tp").read_text()
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "Local.tp"
            for change in (
                template.replace("diagonal", "diagonal2"),
                template.replace("cover", "extra"),
                template.replace("using [cover]", "using []"),
                template.replace("expect", "axiom unused : ⊤\nexpect"),
                template.replace("sort A", "sort B").replace(": A", ": B"),
                template.replace("expect", "op extra : A\nexpect"),
                template.replace("u = v", "u = u"),
                template.replace("⊤", "⊥"),
            ):
                path.write_text(change)
                other, _ = read(path)
                with self.assertRaises(ValueError):
                    wire2.verify(self.data, other)
            for change in (
                template.replace("[cover]", "[cover, cover]"),
                template.replace("[cover]", "[A]"),
                template.replace("[cover]", "[unknown]"),
                template.replace("expect", "theorem"),
                template + "axiom later : ⊤\n",
                "module Local\nsort A\n",
                (EXAMPLES / "source/Local.tp").read_text(),
            ):
                path.write_text(change)
                with self.assertRaises(ValueError):
                    read(path)
        with self.assertRaises(ValueError):
            compile_module(EXAMPLES / "expected/Local.tp")

    def test_hidden_atom_in_proof(self):
        # A valid proof of top with a private cut on an undeclared type.
        cut = ["all", ["atom", "Hidden"], ["top"]]
        p = wire.Packet([], [], ["top"], ["mp", cut, ["intro", ["truth"]], ["gen", ["truth"]]])
        data = wire2.encode(p, ["Hidden"])
        with self.assertRaises(ValueError):
            wire2.decode(data, [])

    def test_cli(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "packet.tpw2"
            path.write_bytes(self.data)
            cmd = [sys.executable, "-I", "-S", "-B", ROOT / "tp.py", "verify", path]

            def invoke(*args):
                return subprocess.run([*cmd, *args], cwd=d, capture_output=True, text=True)

            self.assertNotEqual(invoke().returncode, 0)
            select = ["--expect", EXAMPLES / "expected/Local.tp"]
            self.assertIn("accepted Local.diagonal", invoke(*select).stdout)
            self.assertIn("Wide.interpret", invoke(*select, "--lean").stdout)
            self.assertNotEqual(invoke(*select, "--lean", "--namespace", "A\nend").returncode, 0)
            path.write_bytes(self.data+b"\0")
            self.assertNotEqual(invoke(*select).returncode, 0)


if __name__ == "__main__":
    unittest.main()
