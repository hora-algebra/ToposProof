import GR.PathEquation

/-!
# Comparison theorem for the Einstein equation on infinitesimal paths

The synthetic side quantifies over perfect symmetric maps of paths and
sections of the path projection, with sources of the same geometric kind.
The real side is the matching-family presentation in a fixed smooth atlas.
No existence claim about the initial value problem is used here.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open scoped ContDiff Manifold
universe u
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def pathScalar (a : (classicalAtlas I M).Scalar) : Scalar (glued I M) :=
  (globalScalars I M).symm ((presentation I M).scalar a)

def pathSource (s : (classicalAtlas I M).Tensor) : Bilinear (glued I M) :=
  (bilinear I M).symm ((presentation I M).tensor s)

theorem pathEquation_iff (g : MetricTensor (glued I M))
    (Λ κ : (classicalAtlas I M).Scalar) (S : (classicalAtlas I M).Tensor) :
    let P := presentation I M
    Equation g (pathScalar Λ) (pathScalar κ) (pathSource S) ↔
    LoopEquation (metricEquiv I M g) (P.scalar Λ) (P.scalar κ) (P.tensor S) := by
  intro P
  rw [equation_loop, pathScalar, pathScalar, pathSource, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

def pathSolutions (Λ κ : (classicalAtlas I M).Scalar) (S : (classicalAtlas I M).Tensor) :
    {m : (classicalAtlas I M).Geometry // m.einsteinTensor Λ = (classicalAtlas I M).scale κ S} ≃
    {g : MetricTensor (glued I M) // Equation g (pathScalar Λ) (pathScalar κ) (pathSource S)} :=
  (solutionSpace Λ κ S).trans
    ((metricEquiv I M).subtypeEquiv (fun g => pathEquation_iff g Λ κ S)).symm

end GR.Synthetic.Spacetime

namespace GR.Synthetic.Spacetime
open scoped ContDiff Manifold
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]

/-- The complete fixed-source solution type on the path side. -/
abbrev PathSpacetimes (Λ κ : Scalar (glued Four M)) (S : Bilinear (glued Four M)) :=
  {z : MetricTensor (glued Four M) × VectorField (glued Four M) //
   LorentzSignature z.1.val ∧ Observer z.1.val z.2 ∧ Equation z.1 Λ κ S}

abbrev SmoothSpacetimes (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor) :=
  {z : (Ordinary M).Geometry × (Ordinary M).Vector // Lorentz z.1 ∧ Timelike z.1 z.2 ∧
    z.1.einsteinTensor Λ = (Ordinary M).scale κ S}

/-- Lorentzian geometry, observer and sourced Einstein equation, in both
directions for any fixed preferred smooth atlas in dimension four. -/
def correspondence (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor) :
    SmoothSpacetimes Λ κ S ≃ PathSpacetimes (pathScalar Λ) (pathScalar κ) (pathSource S) :=
  (observedSolutions Λ κ S).trans
    (((metricEquiv Four M).prodCongr (vectorFields Four M)).subtypeEquiv fun z =>
      and_congr (lorentz_paths z.1)
        (and_congr (observer_paths z.1 z.2) (pathEquation_iff z.1 Λ κ S))).symm

theorem smooth_roundtrip (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor)
    (z : SmoothSpacetimes Λ κ S) :
    (correspondence Λ κ S).symm (correspondence Λ κ S z) = z :=
  (correspondence Λ κ S).symm_apply_apply z

theorem path_roundtrip (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor)
    (z : PathSpacetimes (pathScalar Λ) (pathScalar κ) (pathSource S)) :
    correspondence Λ κ S ((correspondence Λ κ S).symm z) = z :=
  (correspondence Λ κ S).apply_symm_apply z

end GR.Synthetic.Spacetime
