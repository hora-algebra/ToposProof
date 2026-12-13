"""Coverage and trust boundaries of the higher-order host exporters."""
from pathlib import Path
import unittest

from frontend.compiler import compile_module
from frontend.expectation import read
from hosts.emit import Agda, Rocq
from hosts.exercise import corpus, coverage
from test_wire import invalid_wires
import wire
import wire2

ROOT = Path(__file__).resolve().parent


class FullHosts(unittest.TestCase):
    hosts = (Agda, Rocq)

    def test_core(self):
        packets = list(corpus())
        self.assertEqual(coverage(packets), 23)
        self.assertEqual(len(packets), 22)
        for host in self.hosts:
            emitter = host()
            for i, data in enumerate(packets):
                src = emitter.render(data, f"Replay{i}")
                self.assertIn("accepted", src)
                self.assertNotIn("postulate", src)
                self.assertNotIn("Admitted", src)

    def test_corpus_framing(self):
        from hosts.exercise import corpus_digest
        cases = list(corpus())
        self.assertEqual(len(corpus_digest(cases)), 64)
        with self.assertRaisesRegex(ValueError, "changed TPW/1"):
            corpus_digest(cases[::-1])
        with self.assertRaisesRegex(ValueError, "changed TPW/1"):
            corpus_digest([cases[0] + cases[1], *cases[2:]])

    def test_same_bytes(self):
        import tempfile
        from hosts.common import compare
        from frontend.interchange import PACKETS
        with tempfile.TemporaryDirectory() as path:
            root = Path(path)
            for name in PACKETS:
                for prefix in ("Pinned", "Wide"):
                    (root / (prefix + name + ".tpw2")).write_bytes(name.encode())
            compare(root, root)
            (root / "WideLocal.tpw2").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "different certificate for Local"):
                compare(root, root)

    def test_bad_wire(self):
        for host in self.hosts:
            emitter = host()
            for data in invalid_wires():
                with self.assertRaises(ValueError):
                    emitter.render(bytes(data), "Rejected")
            with self.assertRaises(ValueError):
                emitter.render(next(corpus()), "A\nB")

    def test_reader(self):
        local = compile_module(ROOT / "examples/source/Local.tp")
        data = wire2.build(local)
        expected = read(ROOT / "examples/expected/Local.tp")[0]
        other = read(ROOT / "examples/expected/Disk.tp")[0]
        for host in self.hosts:
            emitter = host()
            with self.assertRaises(ValueError):
                emitter.render(data, "Missing")
            with self.assertRaises(ValueError):
                emitter.render(data, "Wrong", other)
            with self.assertRaises(ValueError):
                emitter.render(local.binary(), "Legacy", expected)
            p = local.packet()[0]
            p.goal, p.proof = p.premises[0], ["hyp", 0]
            swapped = wire2.encode(p, expected.theory.sorts, expected.key())
            with self.assertRaises(ValueError):
                emitter.render(swapped, "Swap", expected)
            self.assertIn("accepted", emitter.render(data, "Pinned", expected))

    def test_legacy_and_new_profiles(self):
        # The legacy renderer keeps its original predicative scope.
        from portable import Renderer
        packet = wire.Packet([], [], ["all", "Prop", ["top"]], ["gen", ["truth"]])
        data = wire.encode(packet, [])
        with self.assertRaises(ValueError):
            Renderer("agda").render(data, "Legacy")
        for host in self.hosts:
            self.assertIn("accepted", host().render(data, "Classifier"))
