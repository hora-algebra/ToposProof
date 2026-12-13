"""Link the unique auxiliary theorem into the solution object, with all parameters free."""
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
import wire


RESULTS = ("law", "unique_auxiliary", "smooth_auxiliary", "smooth_family")
REQUIRED = ("KL", "add_assoc", "add_comm", "add_neg", "add_zero", "covers", "dist",
            "mul_assoc", "mul_comm", "mul_one", "square_zero", "two_halves")


def application(plan):
    if (plan.targets != ("determined_auxiliary",) or
            tuple(k for k in plan.axioms if not k.startswith("describe")) != REQUIRED):
        raise ValueError("unexpected solution theorem")
    axioms = ", ".join("law_" + k for k in REQUIRED)
    steps = []
    for key in plan.axioms:
        if key in REQUIRED:
            index = REQUIRED.index(key)
            mem = "(.tail _ " * index + "(.head _)" + ")" * index
            step = f"(F.laws law_{key} {mem})"
        else:
            entry = next(r for r in plan.steps if key in r.inputs)
            ax = wire.decode(entry.data).premises[entry.inputs.index(key)]
            ((a, b),) = wire.matching_descriptions([ax])
            step = f"(description_valid {wire.lean_ty(a)} {wire.lean_ty(b)} F.ops)"
        steps.append("    refine Model.Satisfies.cons ?_ " + step)
    return ("import gravity.ChartProblem\nimport comparison.Coordinates\n" +
            geometry.bridge("Families", plan) + """
namespace ToposProof.Gravity.ChartProblem.Applied
open Base Model Koszul Four
universe u v
noncomputable section
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

def assumptions : Hyps ctx := [""" + axioms + """]

theorem same : FamiliesBook.goal_determined_auxiliary = uniqueness := rfl

section
variable {C : Base.{u,v}} [Topos C] {M : Model C} (F : M.TheoryModel assumptions)

/-- Discharge the three total functional relation schemas in every topos. -/
def inputs : M.TheoryModel FamiliesBook.laws where
  ops := F.ops
  laws := by
""" + "\n".join(steps) + """
    intro _ h
    cases h

theorem law : Holds (eval uniqueness F.ops) := by
  rw [← same]
  exact FamiliesBook.interpreted_determined_auxiliary (inputs F)

variable {U : C.Obj} (s : C.Hom C.one (M.obj total)) (e : C.Hom C.one (M.obj axes))
  (d : C.Hom U (M.obj datum)) (m : C.Hom U (M.obj state))

theorem unique_auxiliary :
    Satisfies (frame F.ops s e) d m ↔
      ∃ a : C.Hom U (M.obj aux), Exhibits (frame F.ops s e) d m a ∧
        ∀ {W} (k : C.Hom W U) (b : C.Hom W (M.obj aux)),
          Exhibits (frame F.ops s e) (k ≫ₜ d) (k ≫ₜ m) b → b = k ≫ₜ a :=
  determined F.ops s e d m (law F)
end

abbrev chart := frame (ops I) (Coordinates.sumOp E.one) (Coordinates.axes E.one)

variable {X : Sheaf} (d : Hom X ((model I).obj datum)) (m : Hom X ((model I).obj state))

theorem smooth_auxiliary :
    Satisfies chart d m ↔
      ∃ a : Hom X ((model I).obj aux), Exhibits chart d m a ∧
        ∀ {W : Sheaf} (k : Hom W X) (b : Hom W ((model I).obj aux)),
          Exhibits chart (k ≫ₜ d) (k ≫ₜ m) b → b = E.comp k a := by
  have proof := FamiliesReplay.determined_auxiliary I
  rw [same] at proof
  exact determined (ops I) (Coordinates.sumOp E.one) (Coordinates.axes E.one) d m proof

theorem smooth_family :
    Satisfies chart d m ↔ ∃ z : Hom X (Sol chart),
      z ≫ₜ projection chart = d ∧ z ≫ₜ pair chart = m ∧
      ∀ w : Hom X (Sol chart), w ≫ₜ projection chart = d → w ≫ₜ pair chart = m → w = z :=
  represents chart d m

""" + "\n".join(f"#print axioms {k}" for k in RESULTS) + """
end
end ToposProof.Gravity.ChartProblem.Applied
""")


def apply_checked(tmp, paths):
    p = geometry.checked("Families")
    audit = run(tmp, "FamiliesApplied", application(p), paths, save=True)
    for name in RESULTS:
        if "ToposProof.Gravity.ChartProblem.Applied." + name not in audit:
            raise ValueError("missing result " + name)
        print("PASS", name, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--with-flat", action="store_true",
                        help="Also replay the two vacuum families and their explicit isometry.")
    parser.add_argument("--with-overlap", action="store_true",
                        help="Also check the residual transformation on compatible charts.")
    parser.add_argument("--with-relative", action="store_true",
                        help="Also check the family comparison, including the flat application.")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="toposproof-families-") as dest:
        tmp = Path(dest)
        verify([*geometry.TRACKS, "comparison"], tmp, args.jobs)
        paths = dependency_paths(ROOT / ".lake/packages")
        consumers = {}
        if args.with_flat or args.with_relative:
            from gravity import flat_replay
            consumers["FlatFamily"] = flat_replay.apply_checked
        if args.with_overlap:
            from gravity import overlap_replay
            consumers["Overlap"] = overlap_replay.apply_checked
        consumers["Families"] = apply_checked
        geometry.replay(tmp, paths, list(consumers), packed=True, budget=32000,
                        share=len(consumers) > 1, consumers=consumers)
        if args.with_relative:
            from comparison import relative_replay
            relative_replay.apply_checked(tmp, paths)


if __name__ == "__main__":
    main()
