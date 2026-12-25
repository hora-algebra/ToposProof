"""Discharge the chart and uniqueness hypotheses of the first variation theorem."""
import argparse
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from check import dependency_paths
from comparison import relative_replay, replay as chart
from gravity import family_replay, geometry
from metatheory.replay import run
from verify_lean import verify

RESULTS = ("first_variation", "arrows", "arrows_value", "vacuum", "gauge", "dilation",
           "dilation_arrow")


def application():
    return """import PatchApplied
import FamiliesApplied
import comparison.VariationDilation

namespace ToposProof.Gravity.Relative.First.Applied
open Base Model Four Coordinates Koszul
open Families (Label)
noncomputable section

theorem laws : Jet.Certified := Jet.Applied.certificate

theorem checked : Checked := by
  have h := FamiliesReplay.determined_auxiliary I
  rw [ChartProblem.Applied.same] at h
  exact ⟨laws.coordinate_system, h⟩

theorem first_variation (D : Prescribed) (q : Perturbed) :
    Solves D.over q.over ↔ FirstVariation D q :=
  First.first_variation laws D q

def arrows (D : Prescribed) : Arrows D.arrow ≃ {q : Perturbed // FirstVariation D q} :=
  First.arrows checked laws D

theorem arrows_value (D : Prescribed) (q : {q : Perturbed // FirstVariation D q}) :
    value D.arrow ((arrows D).symm q) = q.val.over :=
  First.arrows_value checked laws D q

theorem vacuum (Λ : SmoothFunction) (q : Perturbed) :
    Solves (vacuumData Λ).over q.over ↔ FirstVariation (vacuumData Λ) q :=
  first_variation _ q

theorem gauge (ξ : Label → SmoothFunction) (D : Prescribed) (q : Perturbed) :
    Solves (D.moved ξ).over (q.moved ξ).over ↔ Solves D.over q.over :=
  gauge_solves ξ laws D q

theorem dilation : Solves (vacuumData zeroFunction).over First.dilation.over ∧
    First.dilation.over ≠ rest.over ∧
    ∀ t : Hom terminal delta, along t First.dilation.over = along t rest.over :=
  ⟨(first_variation _ _).mpr dilation_variation, dilation_points⟩

theorem dilation_arrow : ∃ z w : Arrows (vacuumData zeroFunction).arrow, z ≠ w ∧
    value _ z = First.dilation.over ∧ value _ w = rest.over := by
  let e := (arrows (vacuumData zeroFunction)).symm
  refine ⟨e ⟨_, dilation_variation⟩, e ⟨_, rest_variation⟩, fun h => ?_,
    arrows_value _ _, arrows_value _ _⟩
  exact dilation_points.1 (congrArg (fun q => q.val.over) (e.injective h))

""" + "\n".join(f"#print axioms {n}" for n in RESULTS) + """
end
end ToposProof.Gravity.Relative.First.Applied
"""


# The space separates dual_field from dual_field_iff in the source.
MUTATIONS = (
    ("VariationLinear", "LinearizedField d g H h half Λ Λ' κ κ' S S' :=\n  dual_field_iff",
     "LinearizedField d g H h half Λ Λ' κ κ' S' S :=\n  dual_field_iff", "dual_field "),
    ("VariationSignature", "Cubical.sample x (∑ i, ∑ j, u i * u j * g i j) < 0",
     "Cubical.sample x (∑ i, ∑ j, w i * u j * g i j) < 0", "observer_dual"),
    ("VariationSolutions", "FirstVariation D { q with w := w } ↔",
     "FirstVariation D { q with u := w } ↔", "observer_free"),
    ("VariationGauge", "(varied g fun i j => h i j + Linear.lie diff ξ g i j)",
     "(varied g fun i j => h i j - Linear.lie diff ξ g i j)", "metric_flow"),
    ("VariationFlow", "S (lie d ξ S) := by", "S (fun _ _ => 0) := by", "lie_solves"),
)


def patch(tmp, paths):
    """Save the chart application, so that later modules can import its certificate."""
    audit = run(tmp, "PatchApplied", chart.application(geometry.checked("Patch")), paths, save=True)
    if "ToposProof.Gravity.Jet.Applied.certificate" not in audit:
        raise ValueError("missing chart certificate")


def apply_checked(tmp, paths):
    audit = run(tmp, "VariationApplied", application(), paths)
    for name in RESULTS:
        if "ToposProof.Gravity.Relative.First.Applied." + name not in audit:
            raise ValueError("missing result " + name)
        print("PASS", name, flush=True)
    for mutation in MUTATIONS:
        relative_replay.reject(tmp, paths, *mutation)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="toposproof-variation-") as dest:
        tmp = Path(dest)
        verify([*geometry.TRACKS, "comparison"], tmp, args.jobs)
        paths = dependency_paths(ROOT / ".lake/packages")
        consumers = {"Patch": patch, "Families": family_replay.apply_checked}
        geometry.replay(tmp, paths, list(consumers), packed=True, budget=32000, share=True,
                        consumers=consumers)
        apply_checked(tmp, paths)


if __name__ == "__main__":
    main()
