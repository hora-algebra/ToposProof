import comparison.LocalEquation
import comparison.Solutions

/-! Evaluate the ToposProof formulas on each preferred chart of a smooth
four-manifold, and compare both to smooth data and to the global sheaf law.
A geometry here includes a perfect symmetric matrix, with its inverse on
each chart. No global frame or inverse on the whole manifold is required. -/
namespace ToposProof.Gravity.Chart
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime Four
open scoped ContDiff Manifold
noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (K → ℝ) M]
  [IsManifold 𝓘(ℝ, K → ℝ) ∞ M]

abbrev area (p : M) := GR.Smooth.Manifold.patch K p

variable (N : (atlas K M).Geometry)

private theorem halves {R : Type*} [CommRing R] {x y : R}
    (hx : x + x = 1) (hy : y + y = 1) : x = y := by
  calc
    _ = x * (y + y) := by rw [hy, mul_one]
    _ = (x + x) * y := by ring
    _ = _ := by rw [hx, one_mul]

theorem half_eq (p : M) : N.half p = chartHalf (area p) :=
  halves (R := Functions (area p)) (N.two p) (half_add _)

theorem gamma_eq (p : M) : Patch.gamma (U := area p) (N.g.val p) (N.h p) = N.gamma p := by
  unfold GR.Atlas.Geometry.gamma
  rw [half_eq]
  rfl

theorem ricci_eq (p : M) :
    Patch.Ric (U := area p) (N.g.val p) (N.h p) = GR.ricci (N.holonomyTensor p) := by
  unfold Patch.Ric
  erw [gamma_eq N p, N.loopRicci p]
  rfl

def Laws (Λ κ : (atlas K M).Scalar) (S : (atlas K M).Tensor) : Prop :=
  ∀ p : M, holds (U := area p) (N.g.val p) (N.h p) (Λ.val p) (κ.val p) (S.val p)

theorem laws_iff (Λ κ : (atlas K M).Scalar) (S : (atlas K M).Tensor) :
    Laws N Λ κ S ↔ LoopEquation N Λ κ S := by
  refine forall_congr' fun p => ?_
  erw [field_iff (U := area p) (N.metric p), ricci_eq N p, half_eq N p]
  exact Iff.rfl

variable (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor)

def onAtlas (N : (atlas K M).Geometry) :=
  let P := presentation K M
  Laws N (P.scalar Λ) (P.scalar κ) (P.tensor S)

theorem smooth_iff (g : (Ordinary M).Geometry) :
    onAtlas Λ κ S ((presentation K M).geometry g) ↔
      g.einsteinTensor Λ = (Ordinary M).scale κ S := by
  unfold onAtlas
  rw [laws_iff]
  exact (Spacetime.equivalence g Λ κ S).symm

theorem plot_iff (G : MetricField (glued K M)) :
    onAtlas Λ κ S (metricEquiv K M ((metrics K M).symm G)) ↔
      Equation.EquationAt Λ κ S G := by
  obtain ⟨g,rfl⟩ := (metrics K M).surjective G
  rw [Equation.equationAt_iff, Formal.einstein_iff, Spacetime.intrinsic_iff,
    Equiv.symm_apply_apply]
  exact (laws_iff _ _ _ _).trans (pathEquation_iff g Λ κ S).symm

#print axioms smooth_iff
#print axioms plot_iff
end
end ToposProof.Gravity.Chart
