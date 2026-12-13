"""Rebuild the comparison track and apply the six linked chart proofs to smooth metrics."""
import argparse
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from check import dependency_paths
from comparison.jet import PARAMS
from gravity import geometry
from metatheory.replay import run
from verify_lean import verify

RESULTS = ("certificate", "local_geometry", "perfect", "smooth_comparison",
           "global_equation", "solutions", "comparison_agrees", "covariance", "square_readout",
           "observed_curvature", "square_iff")


def application(bundle):
    if set(bundle.targets) != PARAMS.keys():
        raise ValueError("unexpected chart goals")
    # Compare closed *syntax* in the kernel before transporting a single
    # proof. This checks all names, projections and reconstructed binders.
    tests, inputs = [], []
    for name in bundle.targets:
        rule = name.title().replace("_", "")
        tests.append(f"theorem same_{name} : PatchBook.goal_{name} = {rule}.goal := rfl")
        inputs.append(f"  {name} := (same_{name} ▸ PatchReplay.{name} Four.I)")
    return ("import comparison.Covariance\nimport comparison.MixedRead\n" + geometry.bridge("Patch", bundle) + """
namespace ToposProof.Gravity.Jet.Applied
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime Four Coordinates Chart
open scoped ContDiff Manifold
noncomputable section
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

""" + "\n".join(tests) + """

theorem certificate : Certified where
""" + "\n".join(inputs) + """

section
variable {U : GR.Smooth.Domain K} {g h : Array₂ U}

theorem local_geometry (m : GR.Metric g h) : LocalGeometry g h :=
  specialize certificate m

theorem perfect (g : Array₂ U) :
    Perfect (gram g) ↔ ∃! k : Array₂ U, GR.Metric g k ∧ LocalGeometry g k :=
  from_perfect g certificate

theorem square_readout (g h : Array₂ U) {X : Sheaf}
    (p : Hom X (Region U)) (B : Hom X Rate) :
    Measured.valid ((connection g h).comp p) ((neighbors g h).comp p) B ↔
      B = (riemann g h).comp p :=
  curvature_iff certificate g h (neighbors g h) (displaced_is_shift (symbols g h)) p B

theorem observed_curvature (g h : Array₂ U) {X : Sheaf}
    (p : Hom X (Region U)) (B : Hom X Rate) :
    Observes (connection g h) p B ↔ B = (riemann g h).comp p :=
  observed_iff certificate g h p B

theorem square_iff (g h : Array₂ U) {X : Sheaf}
    (p : Hom X (Region U)) (B : Hom X Rate) :
    Measured.valid ((connection g h).comp p) ((neighbors g h).comp p) B ↔
      Observes (connection g h) p B :=
  (square_readout g h p B).trans (observed_curvature g h p B).symm
end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (K → ℝ) M]
  [IsManifold 𝓘(ℝ, K → ℝ) ∞ M]
  (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor)

theorem smooth_comparison (G : (Ordinary M).Geometry) :
    onPatches Λ κ S (converted G) ↔ G.einsteinTensor Λ = (Ordinary M).scale κ S :=
  smooth Λ κ S certificate G

theorem global_equation (G : MetricField (glued K M)) :
    Presented Λ κ S G ↔ Equation.EquationAt Λ κ S G :=
  plots Λ κ S certificate G

def solutions : SmoothSpacetimes Λ κ S ≃ Solutions Λ κ S :=
  Jet.correspondence Λ κ S certificate

theorem comparison_agrees (z : SmoothSpacetimes Λ κ S) :
    Equation.toPlots Λ κ S (toGlobal Λ κ S certificate (solutions Λ κ S z)) =
      Formal.correspondence Λ κ S z :=
  agrees Λ κ S certificate z

variable {N : Type} [TopologicalSpace N] [ChartedSpace (K → ℝ) N]
  [IsManifold 𝓘(ℝ, K → ℝ) ∞ N]

theorem covariance (d : N ≃ₘ⟮𝓘(ℝ, K → ℝ), 𝓘(ℝ, K → ℝ)⟯ M)
    (z : SmoothSpacetimes Λ κ S) :
    solutions _ _ _ (ordinaryTransfer (rechart d) Λ κ S z) =
      pull (rechart d) Λ κ S certificate (solutions Λ κ S z) :=
  diffeomorphism Λ κ S certificate d z

""" + "\n".join(f"#print axioms {n}" for n in RESULTS) + """
end
end ToposProof.Gravity.Jet.Applied
""")


def apply_checked(tmp, paths):
    bundle = geometry.checked("Patch")
    audit = run(tmp, "PatchApplied", application(bundle), paths)
    for name in RESULTS:
        if "ToposProof.Gravity.Jet.Applied." + name not in audit:
            raise ValueError("missing result " + name)
        print("PASS", name, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="toposproof-chart-") as dest:
        tmp = Path(dest)
        verify(["comparison"], tmp, args.jobs)
        paths = dependency_paths(ROOT / ".lake/packages")
        geometry.replay(tmp, paths, ["Patch"], packed=True, budget=32000)
        apply_checked(tmp, paths)


if __name__ == "__main__":
    main()
