"""Read the residual transformation law in the actual solution context."""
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


RESULTS = ("residual", "change", "smooth")
REQUIRED = ("KL", "add_assoc", "add_comm", "add_neg", "add_zero", "covers",
            "dist", "mul_assoc", "mul_comm", "square_zero")


def application(plan):
    if plan.targets != ("curvature_change", "overlap_residual") or tuple(plan.axioms) != REQUIRED:
        raise ValueError("unexpected overlap theorem")
    return ("import gravity.Overlap\nimport comparison.Coordinates\n" +
            geometry.bridge("Overlap", plan) + """
namespace ToposProof.Gravity.Overlap.Applied
open Base Model Koszul Four
universe u v
noncomputable section
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

theorem same : OverlapBook.goal_overlap_residual = Overlap.goal := rfl

section
variable {C : Base.{u,v}} [Topos C] {M : Model C} (F : M.TheoryModel OverlapBook.laws)

theorem residual : Holds (eval Overlap.goal F.ops) := by
  rw [← same]
  exact OverlapBook.interpreted_overlap_residual F

variable {U : C.Obj} (a b : Local M U) (P Q : C.Hom U (M.obj endo))
  (s : C.Hom C.one (M.obj ChartProblem.total)) (e : C.Hom C.one (M.obj ChartProblem.axes))

theorem change
    (left : Geometric (ChartProblem.frame F.ops s e) a)
    (right : Geometric (ChartProblem.frame F.ops s e) b)
    (maps : Compatible (ChartProblem.frame F.ops s e) a b P Q) :
    SameResidual (ChartProblem.frame F.ops s e) a b P Q :=
  transfer a b P Q F.ops s e (residual F) left right maps
end

abbrev chart := ChartProblem.frame (ops I) (Coordinates.sumOp E.one) (Coordinates.axes E.one)

theorem smooth {X : Sheaf} (a b : Local (model I) X) (P Q : Hom X ((model I).obj endo))
    (left : Geometric chart a) (right : Geometric chart b) (maps : Compatible chart a b P Q) :
    SameResidual chart a b P Q := by
  have checked := OverlapReplay.overlap_residual I
  rw [same] at checked
  exact transfer a b P Q (ops I) (Coordinates.sumOp E.one) (Coordinates.axes E.one)
    checked left right maps

""" + "\n".join(f"#print axioms {k}" for k in RESULTS) + """
end
end ToposProof.Gravity.Overlap.Applied
""")


def apply_checked(tmp, paths):
    audit = run(tmp, "OverlapApplied", application(geometry.checked("Overlap")), paths)
    for name in RESULTS:
        if "ToposProof.Gravity.Overlap.Applied." + name not in audit:
            raise ValueError("missing result " + name)
        print("PASS", name, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="toposproof-overlap-") as dest:
        tmp = Path(dest)
        verify([*geometry.TRACKS, "comparison"], tmp, args.jobs)
        paths = dependency_paths(ROOT / ".lake/packages")
        geometry.replay(tmp, paths, ["Overlap"], packed=True, budget=32000)
        apply_checked(tmp, paths)


if __name__ == "__main__":
    main()
