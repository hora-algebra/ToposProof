"""Regression tests for the internal theory. No interpretation is assumed."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from developments.ring import O, R, mul
from developments.sdg import D, book, i, sdg
from prooflib import eq, forall, imp
import theory as th
import toposproof as tp

ROOT = Path(__file__).resolve().parent
ZERO_DEPS = ["add_assoc", "add_neg", "add_zero", "dist"]


class SDG(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.full = th.Theory(sdg())
        cls.reduced = th.Theory(sdg(False))
        cls.ring = th.compile_book(cls.full, book(), "mul_zero")
        cls.cancel = th.compile_book(cls.full, book(), "KL_cancel")

    def test_cancellation(self):
        report, core = th.verify(self.full, self.cancel)
        expected = forall([("b", R)], imp(
            forall([("d", D)], eq(mul(i("d"), "b"), O)), eq("b", O)))
        self.assertEqual(report["goal"], tp.elaborate(expected, self.full.ops))
        self.assertEqual(report["dependencies"]["KL_cancel"], ["KL", *ZERO_DEPS])
        self.assertEqual(report["direct"]["KL_cancel"], ["mul_zero", "slope_unique"])
        self.assertEqual(report["direct"]["slope_unique"], ["affine_injective"])
        self.assertEqual(report["direct"]["affine_injective"], ["KL"])
        self.assertEqual(set(self.cancel["assumptions"]), {"KL", *ZERO_DEPS})
        tp.replay(core)

    def test_remove_kl(self):
        with self.assertRaisesRegex(ValueError, "reference KL"):
            th.verify(self.reduced, self.cancel)
        summary, _ = th.verify(self.reduced, self.ring)
        self.assertEqual(summary["dependencies"]["mul_zero"], ZERO_DEPS)
        self.assertEqual(summary["goal"], tp.elaborate(
            forall([("x", R)], eq(mul("x", O), O)), self.full.ops))

    def test_forgery(self):
        c = copy.deepcopy(self.cancel)
        del c["assumptions"]["KL"]
        with self.assertRaisesRegex(ValueError, "assumption mismatch"):
            th.verify(self.full, c)
        # Removing the transitive dependency and relabelling the import is insufficient.
        c["theorems"][1]["proof"] = ["use", "add_assoc"]
        with self.assertRaisesRegex(ValueError, "wrong hypothesis"):
            th.verify(self.reduced, c)
        # A theory may not replace an axiom with a different statement of the same name.
        weakened = sdg()
        weakened["axioms"]["KL"] = weakened["axioms"]["KL"][1]
        with self.assertRaisesRegex(ValueError, "assumption mismatch"):
            th.verify(th.Theory(weakened), self.cancel)

    def test_external_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            def cli(name, args, ok=True):
                run = subprocess.run([sys.executable, "-B", *args], capture_output=True,
                                     cwd=ROOT, text=True, env={"PATH": ""})
                self.assertEqual(run.returncode, 0 if ok else 1, run.stderr)
                path = Path(tmp) / name
                path.write_text(run.stdout if ok else run.stderr)
                return path
            full, base, source = [cli(k, ["-m", "developments.sdg", k])
                                  for k in ("theory", "without-KL", "book")]
            cmd = ["-I", "-S", "theory.py"]
            ring, kl = [cli(k, cmd + ["compile", full, source, "--target", k])
                        for k in ("mul_zero", "KL_cancel")]
            result = cli("dependencies", cmd + ["check", base, ring])
            self.assertEqual(json.loads(result.read_text())["dependencies"]["mul_zero"], ZERO_DEPS)
            rejection = cli("rejected", cmd + ["check", base, kl], ok=False)
            self.assertIn("reference KL", rejection.read_text())
            core = cli("core", cmd + ["core", full, kl])
            cli("replay", ["-I", "-S", "toposproof.py", "check", core])


class DifferentialCalculus(unittest.TestCase):
    def test_exact_conclusions(self):
        from developments.sdg import END, derivative
        from developments.ring import add, vars_r
        from prooflib import app, exists, lam
        f, g, x, u, v = "f", "g", "x", "u", "v"
        fg = lam("t", R, mul(app(f, "t"), app(g, "t")))
        slope = add(mul(u, app(g, x)), mul(app(f, x), v))
        expected = {
            "derivative_exists": forall([(f, END), (x, R)], exists(u, R, derivative(f, x, u))),
            "derivative_unique": forall([(f, END), *vars_r(x, u, v)],
                                        imp(derivative(f, x, u),
                                            imp(derivative(f, x, v), eq(u, v)))),
            "product_rule": forall([(f, END), (g, END), *vars_r(x, u, v)],
                                   imp(derivative(f, x, u),
                                       imp(derivative(g, x, v), derivative(fg, x, slope)))),
        }
        t = th.Theory(sdg())
        for k, goal in expected.items():
            report, _ = th.verify(t, th.compile_book(t, book(), k))
            self.assertEqual(report["goal"], tp.elaborate(goal, t.ops))
            self.assertEqual("KL" in report["dependencies"][k], k != "product_rule")

    def test_existence_versus_conditional_product_rule(self):
        t = th.Theory(sdg())
        product = th.compile_book(t, book(), "product_rule")
        existence = th.compile_book(t, book(), "derivative_exists")
        th.verify(th.Theory(sdg(False)), product)
        with self.assertRaisesRegex(ValueError, "reference KL"):
            th.verify(th.Theory(sdg(False)), existence)
        no_square = sdg()
        del no_square["axioms"]["square_zero"]
        with self.assertRaisesRegex(ValueError, "reference square_zero"):
            th.verify(th.Theory(no_square), product)
        th.verify(th.Theory(no_square), existence)
