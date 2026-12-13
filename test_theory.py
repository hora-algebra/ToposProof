import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import theory as th
import toposproof as tp
from prooflib import (Fact, app, arr, atom, beta, eq, forall, hyp, lam, refl,
                      subst, use)

ROOT = Path(__file__).resolve().parent
DIR = ROOT / "examples" / "theories"
V = atom("V")
A = atom("A")
TOP = ["top"]


def load(k):
    return tp.load(DIR / (k + ".json"))


def split():
    ri = use("ri", load("retraction")["axioms"]["ri"])

    def body(z):
        return app("i", app("r", z))

    e = lam("a", A, body("a"))
    q = beta(e, "x")
    f = beta(e, app(e, "x")).then(q.under(body),
                                  ri.at(app("r", "x")).under(lambda z: app("i", z)),
                                  q.symm())
    proof = f.generalize(("x", A))
    return dict(sorts={"V": A}, operations={"e": e}, proofs={"idem": proof.proof})


class Theories(unittest.TestCase):
    def setUp(self):
        self.src = th.Theory(load("idempotent"))
        self.dst = th.Theory(load("retraction"))
        self.cert = th.compile_book(self.src, load("image"))

    def test_transport(self):
        self.assertEqual(load("split"), split())
        i = th.Interpretation(self.src, self.dst, split())
        report, core = th.verify(self.dst, i.translate(self.cert))
        self.assertEqual(report["direct"]["image_image_fixed"], ["image_idem"])
        self.assertEqual(report["dependencies"]["image_image_fixed"], ["ri"])
        # Check the exact expected image, not just successful type checking.
        def e(z):
            return app(split()["operations"]["e"], z)
        expected = forall([("y", A)], eq(["ex", "x", A, eq(e("x"), "y")], eq(e("y"), "y")))
        self.assertEqual(report["goal"], tp.elaborate(expected, self.dst.ops))
        tp.replay(core)
        self.assertEqual(core["goal"][:2], ["all", arr(A, atom("B"))])

    def test_cli_isolated(self):
        def run(*args):
            return subprocess.check_output([sys.executable, "-I", "-S", "-B", *args],
                                           cwd=ROOT, text=True, env={"PATH": ""})
        with tempfile.TemporaryDirectory() as tmp:
            a, b, c = [Path(tmp) / x for x in "abc"]
            src, dst = DIR / "idempotent.json", DIR / "retraction.json"
            a.write_text(run("theory.py", "compile", src, DIR / "image.json"))
            b.write_text(run("theory.py", "interpret", src, dst, DIR / "split.json",
                             "--certificate", a))
            report = json.loads(run("theory.py", "check", dst, b))
            self.assertEqual(report["dependencies"]["image_image_fixed"], ["ri"])
            c.write_text(run("theory.py", "core", dst, b))
            self.assertTrue(run("toposproof.py", "check", c).startswith("accepted "))

    def test_bad_interpretations(self):
        for key, entry, value in [
            ("operations", "e", "r"), ("operations", "e", None),
            ("operations", "e", lam("x", A, "x")),
            ("sorts", "V", atom("Unknown")), ("proofs", "idem", None),
            ("proofs", "idem", ["use", "idem"]), ("proofs", "idem", ["hyp", 0]),
            ("proofs", "idem", ["gen", ["x", ["refl"]]]),
        ]:
            m = split()
            if value is None:
                del m[key][entry]
            else:
                m[key][entry] = value
            with self.subTest(m=m), self.assertRaises(ValueError):
                th.Interpretation(self.src, self.dst, m)
        spec = load("retraction")
        spec["axioms"] = {}
        with self.assertRaisesRegex(ValueError, "unknown or forward"):
            th.Interpretation(self.src, th.Theory(spec), split())

    def test_unused_axiom_still_needs_a_proof(self):
        spec = load("idempotent")
        spec["axioms"]["nontrivial"] = ["bot"]
        src = th.Theory(spec)
        th.verify(src, self.cert)
        m = split()
        m["proofs"]["nontrivial"] = ["truth"]
        with self.assertRaisesRegex(ValueError, "rule does not match"):
            th.Interpretation(src, self.dst, m)

    def test_invalid_theory(self):
        for slot, value in [
            ("sorts", ["V", "V"]), ("sorts", ["bad name"]),
            ("operations", {"e": arr(V, A)}), ("operations", {"e": V}),
            ("axioms", {"p": "e"}), ("axioms", {"p": ["all", "x", A, TOP]}),
            ("axioms", {"p": eq("bad", "bad")}),
        ]:
            spec = load("idempotent")
            spec[slot] = value
            with self.subTest(spec=spec), self.assertRaises(ValueError):
                th.Theory(spec)

    def test_manifest(self):
        for slot, value in [
            ("format", "ToposProof/1"), ("signature", {}), ("assumptions", {}),
            ("assumptions", {"idem": TOP}), ("theorems", []),
        ]:
            bad = {**self.cert, slot: value}
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                th.verify(self.src, bad)
        bad = copy.deepcopy(self.cert)
        bad["assumptions"]["idem"][2][1][1][1] = True
        with self.assertRaisesRegex(ValueError, "assumption mismatch"):
            th.verify(self.src, bad)
        changed = load("idempotent")
        changed["axioms"]["idem"] = TOP
        with self.assertRaisesRegex(ValueError, "assumption mismatch"):
            th.verify(th.Theory(changed), self.cert)

    def test_references(self):
        idem = load("idempotent")["axioms"]["idem"]
        ax = use("idem", idem)
        a = ax.row("a")
        b = use("a", idem).row("b")
        c = use("b", idem).row("c")
        independent = refl("e").row("identity")
        book = {"theorems": [a, independent, b, c]}
        cert = th.compile_book(self.src, book)
        self.assertEqual([r["name"] for r in cert["theorems"]], ["a", "b", "c"])
        report, _ = th.verify(self.src, cert)
        self.assertEqual(report["dependencies"]["c"], ["idem"])
        for rows in ([a, a], [b, a], [use("a", idem).row("a")], [ax.row("idem")],
                     [a, hyp(0, idem).row("b")], [a, Fact(TOP, ["use", "a"]).row("b")]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                th.compile_book(self.src, {"theorems": rows})
        # An explicit hyp may not smuggle in an ambient axiom under a binder.
        bad = copy.deepcopy(cert)
        bad["theorems"][1]["proof"] = ["hyp", 0]
        with self.assertRaisesRegex(ValueError, "local"):
            th.verify(self.src, bad)
        bad = copy.deepcopy(cert)
        bad["theorems"].insert(0, th.compiled_row(self.src, independent))
        with self.assertRaisesRegex(ValueError, "unused"):
            th.verify(self.src, bad)

    def test_hidden_undeclared_sort(self):
        # The forbidden atom appears only in a proof annotation.
        p = ["inst", ["all", "f", arr(A, A), TOP], lam("x", A, "x"),
             ["gen", ["f", ["truth"]]]]
        with self.assertRaisesRegex(ValueError, "undeclared sort"):
            th.compile_book(self.src, {"theorems": [Fact(TOP, p).row("t")]})

    def test_compound_sort(self):
        # Interpretation V ↦ A × A, e ↦ identity. The source proof uses
        # both a fresh witness and the extra binder in equality transport.
        prod = ["prod", A, A]
        f = lam("u", prod, "u")
        m = {"sorts": {"V": prod}, "operations": {"e": f},
             "proofs": {"idem": ["gen", ["u", ["beta"]]]}}
        i = th.Interpretation(self.src, self.dst, m)
        report, _ = th.verify(self.dst, i.translate(self.cert))
        self.assertEqual(report["dependencies"]["image_image_fixed"], [])
        self.assertEqual(report["goal"][1], prod)

    def test_capture_avoiding_authoring(self):
        t = subst(lam("y", A, lam("z", A, "x")), "x", "y")
        self.assertEqual(tp.elaborate(t, ("y",)), ["lam", A, ["lam", A, ["var", 2]]])
