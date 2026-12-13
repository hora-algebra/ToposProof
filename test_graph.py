"""The graph presentation must preserve each explicit TPW/1 packet and statement."""
import re
from pathlib import Path
import subprocess
import sys
import unittest

from backend.check import corpus
from backend.graph import Graph
from developments import sdg
import link
import theory as th
import wire

ROOT = Path(__file__).resolve().parent


class ConstructorGraphs(unittest.TestCase):
    def test_octets_and_statements(self):
        plan = link.plan(th.Theory(sdg.sdg()), sdg.book(), ["product_rule", "KL_cancel"])
        for p in (corpus(), plan):
            src = link.render(p, packed=True)
            octets = re.findall(r'tpBytes% "([0-9 ]+)"', src)
            self.assertEqual([bytes(map(int, row.split())) for row in octets],
                             [step.data for step in p.steps])
            self.assertEqual(src.count("tpWitness%"), len(p.steps))
            for step in p.steps:
                pkt = wire.decode(step.data)
                witness = Graph().witness(pkt)
                self.assertIn(witness, src)
                nodes = witness.split('"')[1].split()
                for i, node in enumerate(nodes):
                    tag, *edges = node.split(",")
                    self.assertRegex(tag, r"^[a-zA-Z0-9.]+$")
                    self.assertTrue(all(0 <= int(k) < i for k in edges))
                self.assertTrue(nodes[-1].startswith("Deriv."))
            plain = link.render(p)
            for out in (plain, src):
                self.assertEqual(out.count(" : Witness stmt"), len(p.steps))
                for goal in p.targets:
                    self.assertIn(f"proof_{goal}.in_model F", out)
            self.assertNotIn("backend.Graph", plain)

    def test_types_and_contexts_preserve_numbering(self):
        class Direct(Graph):
            def ty(self, a):
                return self._type(a)

            def ctx(self, g):
                return self.seq(self.ty_type, list(map(self.ty, g)))

        plan = link.plan(th.Theory(sdg.sdg()), sdg.book(), ["product_rule", "KL_cancel"])
        for step in (*corpus().steps, *plan.steps):
            p = wire.decode(step.data)
            self.assertEqual(Graph().witness(p), Direct().witness(p))


    def test_cli(self):
        d = ROOT / "examples/theories"
        output = subprocess.check_output(
            [sys.executable, "-I", "-S", ROOT / "link.py", d / "idempotent.json",
             d / "image.json", "image_fixed", "--packed"], text=True)
        self.assertIn("import backend.Graph", output)
        self.assertIn("proof_image_fixed.in_model F", output)
        self.assertIn('tpBytes% "84 80 1 ', output)
