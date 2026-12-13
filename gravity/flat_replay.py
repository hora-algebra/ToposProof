"""Replay the two vacuum certificates and compare two points of the solution object over D."""
import argparse
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from check import dependency_paths
from gravity import geometry
from metatheory.replay import run
from verify_lean import verify


RESULTS = ("chart_law", "flat_law", "family", "vacua", "isometric_vacua")
RING = ("add_assoc", "add_comm", "add_neg", "add_zero",
        "dist", "mul_assoc", "mul_comm", "mul_one")


def application(plan):
    if (plan.targets != ("coordinate_system", "observed_vacuum") or
            tuple(plan.axioms) != RING):
        raise ValueError("unexpected flat solution plan")
    return ("import comparison.DilationGauge\n" + geometry.bridge("FlatFamily", plan) + """
namespace ToposProof.Gravity.Dilation.Applied
open Base Model Koszul Four
noncomputable section
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

theorem coordinates : FlatFamilyBook.goal_coordinate_system = Jet.CoordinateSystem.goal := rfl
theorem observed : FlatFamilyBook.goal_observed_vacuum = Flat.goal := rfl

theorem chart_law : Law I Jet.CoordinateSystem.goal :=
  coordinates ▸ FlatFamilyReplay.coordinate_system I

theorem flat_law : Law I Flat.goal :=
  observed ▸ FlatFamilyReplay.observed_vacuum I

theorem family {X : Sheaf} (d : Hom X delta) :
    ∃ z : Hom X SpaceOfSolutions, Realizes d z ∧
      ∀ w : Hom X SpaceOfSolutions, Realizes d w → w = z :=
  solution chart_law flat_law d

theorem vacua :
    ∃ z w : Hom delta SpaceOfSolutions,
      Realizes (E.ident delta) z ∧ Realizes (origin delta) w ∧
      Mono (E := E) z ∧ (∃ u : Hom terminal SpaceOfSolutions, w = E.comp (E.bang delta) u) ∧
      (∀ p : Hom terminal delta, E.comp p z = E.comp p w) ∧
      firstCoeff (spatial z) = 1 ∧ firstCoeff (spatial w) = 0 ∧
      tensor z ≠ tensor w ∧ z ≠ w := by
  obtain ⟨z,h,_⟩ := family (E.ident delta)
  obtain ⟨w,k,_⟩ := family (origin delta)
  exact ⟨z, w, h, k, monic h, constant_solution k, same_points h k, separate h k⟩

theorem isometric_vacua :
    ∃ z w : Hom delta SpaceOfSolutions,
      Realizes (E.ident delta) z ∧ Realizes (origin delta) w ∧
      Isometry w z (stretch (E.ident delta)) (grow (E.ident delta)) ∧
      tensor z ≠ tensor w := by
  obtain ⟨z,w,h,k,_,_,_,_,_,ne,_⟩ := vacua
  exact ⟨z, w, h, k, isometric _ k h, ne⟩

""" + "\n".join(f"#print axioms {k}" for k in RESULTS) + """
end
end ToposProof.Gravity.Dilation.Applied
""")


def apply_checked(tmp, paths):
    audit = run(tmp, "FlatApplied", application(geometry.checked("FlatFamily")), paths, save=True)
    for name in RESULTS:
        if "ToposProof.Gravity.Dilation.Applied." + name not in audit:
            raise ValueError("missing result " + name)
        print("PASS", name, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="toposproof-flat-") as dest:
        tmp = Path(dest)
        verify([*geometry.TRACKS, "comparison"], tmp, args.jobs)
        paths = dependency_paths(ROOT / ".lake/packages")
        geometry.replay(tmp, paths, ["FlatFamily"], packed=True, budget=32000)
        apply_checked(tmp, paths)


if __name__ == "__main__":
    main()
