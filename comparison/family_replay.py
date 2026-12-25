"""Discharge the certificates used by the comparison with smooth families and global solutions."""
import argparse
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from check import dependency_paths
from comparison import relative_replay
from comparison import replay as patch_replay
from gravity import family_replay, flat_replay, geometry
from metatheory.replay import run
from verify_lean import verify

RESULTS = ("families", "members", "parameters", "spacetime_change", "unique_pullback",
           "global_solutions", "recovered_solutions", "earlier_comparison",
           "spacetime_naturality", "scaled_arrow", "manifold_solutions", "manifold_unique",
           "manifold_comparison", "manifold_naturality")

# Reverse a change of coordinates, exchange Λ and κ, ask for one member only,
# repeat one of the two paths, differentiate in the wrong direction, compare
# observers at the wrong point, and test one copy of ℝ⁴ in place of all.
MUTATIONS = (
    ("FamilyShear", "φ.Pulls m m' ↔ (fields P m').val = changed φ (fields P m).val",
     "φ.Pulls m m' ↔ (fields P m').val = changed φ.symm (fields P m).val", "pulls_iff"),
    ("FamilySolutions", "Relative.Solves (dataOf D) m ↔ ∀ p, Solves (D.Λ p) (D.κ p)",
     "Relative.Solves (dataOf D) m ↔ ∀ p, Solves (D.κ p) (D.Λ p)", "solves_members"),
    ("FamilyTerminal", "s.val.1.val.val.comp (pairPath x a b)) ∧",
     "s.val.1.val.val.comp (pairPath x a a)) ∧", "recovered_same"),
    ("FamilyCurvature", "(entry₄ ((jet g h).comp p) i b c a).app x := by\n  have",
     "(entry₄ ((jet g h).comp p) b i c a).app x := by\n  have", "symbol_step"),
    ("FamilySolutions", "Relative.Solves (dataOf D) m ↔ ∀ p, Solves",
     "Relative.Solves (dataOf D) m ↔ ∃ p, Solves", "solves_members"),
    ("FamilyDiffeo", "= φ.onVector (fun i => read (u i))",
     "= φ.symm.onVector (fun i => read (u i))", "pullback_ordinary"),
    ("FamilyOpenPull", "read (u a) (fun c => read (f c) v) := by\n  rw [pullbackBy_ring]",
     "read (u a) v := by\n  rw [pullbackBy_ring]", "pullbackBy_iff"),
    ("FamilyDescent", "Einstein g Λ κ S ↔ ∀ φ : Placement M, Einstein",
     "Einstein g Λ κ S ↔ ∃ φ : Placement M, Einstein", "einstein_placed"),
)


def application():
    return """import PatchApplied
import RelativeApplied
import comparison.FamilyDiffeo
import comparison.FamilyExample
import comparison.FamilyManifold

namespace ToposProof.Gravity.Families.Applied
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime GR.Smooth
open Base Model Four Coordinates Koszul
open scoped ContDiff Manifold
noncomputable section

theorem checked : Relative.Checked := Relative.Applied.checked
theorem laws : Jet.Certified := Jet.Applied.certificate

section
variable {J J' : Type} [Fintype J] [Fintype J'] {P : Domain J} {P' : Domain J'}
  (D : Prescribed P)

def families : Relative.Arrows (given D) ≃ Family D := arrows checked laws D

theorem members (m : Relative.Fields (Param P)) :
    Relative.Solves (dataOf D) m ↔ ∀ p, Solves (D.Λ p) (D.κ p) (fun i j => D.S i j p)
      (fun i j => (fields P m).val.1 i j p) (fun i => (fields P m).val.2 i p) :=
  solves_members laws D m

theorem parameters (F : Map P' P) (w : Relative.Arrows (given D)) :
    families (D.reparam F) (pullArrow F D w) = Family.reparam F (families D w) :=
  arrows_reparam F checked laws D w

variable [DecidableEq J] (φ : ParamChange P)

theorem spacetime_change (w : Relative.Arrows (given D))
    (w' : Relative.Arrows (given (D.change φ))) :
    φ.Pulls (Relative.value _ w) (Relative.value _ w') ↔
      families (D.change φ) w' = Family.change φ (families D w) :=
  φ.arrows_change checked laws D w w'

theorem unique_pullback (w : Relative.Arrows (given D)) :
    ∃! w' : Relative.Arrows (given (D.change φ)),
      φ.Pulls (Relative.value _ w) (Relative.value _ w') :=
  φ.arrows_pull checked laws D w
end

def global_solutions {Λ κ : Spacetime → ℝ} {S : Label → Label → Spacetime → ℝ}
    (hΛ : ContDiff ℝ ∞ Λ) (hκ : ContDiff ℝ ∞ κ) (hS : ∀ i j, ContDiff ℝ ∞ (S i j)) :
    Relative.Arrows (constant hΛ hκ hS) ≃ Coordinate Λ κ S :=
  globalSolutions hΛ hκ hS checked laws

variable (Λ κ : Flat.Scalar) (S : Flat.Tensor)

def recovered_solutions : SmoothSpacetimes Λ κ S ≃ Relative.Arrows (flatData Λ κ S) :=
  recovered Λ κ S checked laws

theorem earlier_comparison (z : SmoothSpacetimes Λ κ S) (s : Jet.Solutions Λ κ S) :
    Jet.correspondence Λ κ S laws z = s ↔
      SameSolution Λ κ S (recovered_solutions Λ κ S z) s := by
  rw [← earlier_agrees Λ κ S checked laws z]
  exact earlier_iff Λ κ S checked laws _ s

theorem spacetime_naturality
    (e : Spacetime ≃ₘ⟮𝓘(ℝ, Label → ℝ), 𝓘(ℝ, Label → ℝ)⟯ Spacetime)
    (z : SmoothSpacetimes Λ κ S) :
    (ofDiffeomorph e).Pullback (Relative.value _ (recovered_solutions Λ κ S z))
      (Relative.value _ (recovered_solutions _ _ _ (ordinaryTransfer (rechart e) Λ κ S z))) :=
  recovered_natural Λ κ S e checked laws z

/-- The vacuum metrics p · diag(-1,1,1,1), for p > 0, as one arrow. -/
def scaled_arrow : Relative.Arrows (given vacuum) := (families vacuum).symm scaled

section manifolds
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Label → ℝ) M]
  [IsManifold 𝓘(ℝ, Label → ℝ) ∞ M]
  (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor)

/-- Solutions on M are compatible arrows, one for each embedded copy of ℝ⁴. -/
def manifold_solutions : SmoothSpacetimes Λ κ S ≃ {w : Local Λ κ S // Compatible Λ κ S w} :=
  manifoldSolutions Λ κ S checked laws

theorem manifold_unique (w : Local Λ κ S) (c : Compatible Λ κ S w) :
    ∃! z : SmoothSpacetimes Λ κ S, localArrows Λ κ S checked laws z = w :=
  localArrows_unique Λ κ S checked laws w c

theorem manifold_comparison (z : SmoothSpacetimes Λ κ S) (φ : Placement M) :
    SameSolution _ _ _ ((manifold_solutions Λ κ S z).val φ)
      (Jet.correspondence _ _ _ laws (restrictTo Λ κ S z φ)) :=
  (manifold_agrees Λ κ S checked laws z φ).1

theorem manifold_naturality {N : Type} [TopologicalSpace N] [ChartedSpace (Label → ℝ) N]
    [IsManifold 𝓘(ℝ, Label → ℝ) ∞ N]
    (e : N ≃ₘ⟮𝓘(ℝ, Label → ℝ), 𝓘(ℝ, Label → ℝ)⟯ M)
    (z : SmoothSpacetimes Λ κ S) (φ : Placement N) :
    Relative.value _ ((manifold_solutions _ _ _ (ordinaryTransfer (rechart e) Λ κ S z)).val φ) =
      Relative.value _ ((manifold_solutions Λ κ S z).val (image e φ)) :=
  manifold_natural Λ κ S checked laws e z φ
end manifolds

""" + "\n".join(f"#print axioms {n}" for n in RESULTS) + """
end
end ToposProof.Gravity.Families.Applied
"""


def patches(tmp, paths):
    bundle = geometry.checked("Patch")
    run(tmp, "PatchApplied", patch_replay.application(bundle), paths, save=True)


def apply_checked(tmp, paths):
    run(tmp, "RelativeApplied", relative_replay.application(), paths, save=True)
    audit = run(tmp, "FamilyApplied", application(), paths)
    for name in RESULTS:
        if "ToposProof.Gravity.Families.Applied." + name not in audit:
            raise ValueError("missing result " + name)
        print("PASS", name, flush=True)
    for mutation in MUTATIONS:
        relative_replay.reject(tmp, paths, *mutation)


def link(tmp, paths):
    consumers = {"Patch": patches, "FlatFamily": flat_replay.apply_checked,
                 "Families": family_replay.apply_checked}
    geometry.replay(tmp, paths, list(consumers), packed=True, budget=32000,
                    share=True, consumers=consumers)
    apply_checked(tmp, paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="toposproof-smooth-families-") as dest:
        tmp = Path(dest)
        verify([*geometry.TRACKS, "comparison"], tmp, args.jobs)
        link(tmp, dependency_paths(ROOT / ".lake/packages"))


if __name__ == "__main__":
    main()
