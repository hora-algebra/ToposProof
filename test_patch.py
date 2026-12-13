"""Keep the jet calculations tied to the checked transport law."""
from functools import lru_cache
from pathlib import Path
import unittest

from comparison import jet, replay
from developments import patch as p
from gravity.geometry import checked
from prooflib import eq
import theory
import toposproof as tp


@lru_cache(maxsize=1)
def patch_plan():
    return checked("Patch")


class JetProof(unittest.TestCase):
    def test_scope(self):
        bundle = patch_plan()
        self.assertEqual(len(bundle.steps), 140)
        self.assertEqual(sum(len(r.data) for r in bundle.steps), 617398)
        self.assertEqual(set(bundle.axioms), {"KL", "add_assoc", "add_comm", "add_neg",
            "add_zero", "dist", "mul_assoc", "mul_comm", "mul_one", "square_zero", "two_halves"})
        self.assertTrue({"christoffel_unique", "extension_law", "combine_trilinear", "rates_trilinear",
            "square_transport", "mixed_unique", "observation_unique", "frame_transpose",
            "ricci_forced", "scalar_forced"} <= {r.name for r in bundle.steps})

    def test_open_formulas(self):
        root = Path(__file__).resolve().parent
        self.assertEqual(jet.render(patch_plan()), (root / "comparison/JetSyntax.lean").read_text())

    def test_application(self):
        bundle = patch_plan()
        source = replay.application(bundle)
        for key in bundle.targets:
            self.assertIn(f"theorem same_{key} : PatchBook.goal_{key} =", source)
            self.assertIn(f"same_{key} ▸ PatchReplay.{key} Four.I", source)
        self.assertIn("theorem certificate : Certified where", source)
        self.assertIn("theorem covariance", source)
        self.assertIn("def solutions : SmoothSpacetimes", source)
        self.assertIn("def causal_solutions : SmoothSpacetimes", source)
        self.assertIn("Causal.correspondence Λ κ S certificate", source)
        self.assertIn("Order.CrossNegative z.val.1.val z.val.2 w.val.2", source)
        self.assertIn("Causal.oriented_natural Λ κ S certificate (rechart d) z", source)
        for name in replay.RESULTS:
            self.assertIn(f"#print axioms {name}\n", source)

    def test_conclusions(self):
        t = theory.Theory(p.signature())
        goals = {row["name"]: row["goal"] for row in p.book()["theorems"]}
        def inspect(name):
            result, inputs, names = goals[name], [], []
            while result[0] == "all":
                names.insert(0, result[1])
                result = result[3]
            while result[0] == "imp":
                inputs.append(result[1])
                result = result[2]
            return inputs, result, (*names, *t.ops)
        hyps, conclusion, ctx = inspect("patch_curvature")
        self.assertEqual(hyps[2:], [eq(p.nearby("G", "P"), "N"),
                                    eq(p.tensorial.computed("G", "P"), "C")])
        observed = conclusion[1][2][2][2]
        self.assertEqual(tp.elaborate(observed, ctx),
                         tp.elaborate(p.observed.measures("G", "N", "C"), ctx))
        # The fourth input vector is transported around a square. Its
        # arbitrary mixed velocity must not become a fifth argument of C.
        q = observed
        for _ in range(4):
            self.assertEqual(q[2], p.V)
            q = q[3]
        self.assertEqual(q[2], p.J)
        hyps, result, _ = inspect("patch_scalar")
        self.assertEqual(hyps[-1][2], "z")
        flat = p.matrix_product("s", "g")
        self.assertEqual(result[1], p.contraction.scalar_law("s", "e", flat, "T", "z"))
        self.assertEqual(result[2][0], "all")
        self.assertEqual(result[2][3][2], eq("y", "z"))
