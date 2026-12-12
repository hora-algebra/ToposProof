import GR.SheafEinstein

/-!
# Equivalence of ordinary and sheaf Einstein spacetimes

The target variables range over all metric pairings and observer
sections of the specified kind in the sheaf model. Existence and
uniqueness of the auxiliary geometric data have been proved separately.
The equivalence also descends to time orientations.
-/
noncomputable section
namespace GR.Synthetic.Formal
open Spacetime
open scoped ContDiff Manifold
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]

def solutionMap (a b : Scalar (glued Four M)) (s : Bilinear (glued Four M)) :
    EinsteinSpacetimes a b s ≃ Solutions (functionOf a) (functionOf b) (tensorOf s) :=
  ((metrics Four M).prodCongr (fields Four M)).subtypeEquiv fun z =>
    (and_congr (lorentz_iff z.1.val)
      (and_congr (observer_iff z.1.val z.2) (einstein_iff z.1 a b s))).symm

variable (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor)

abbrev Spacetimes :=
  Solutions (functionOf (pathScalar Λ)) (functionOf (pathScalar κ)) (tensorOf (pathSource S))

def correspondence : SmoothSpacetimes Λ κ S ≃ Spacetimes Λ κ S :=
  (intrinsicCorrespondence Λ κ S).trans (solutionMap _ _ _)

theorem smooth_roundtrip (z : SmoothSpacetimes Λ κ S) :
    (correspondence Λ κ S).symm (correspondence Λ κ S z) = z :=
  (correspondence Λ κ S).symm_apply_apply z

theorem sheaf_roundtrip (z : Spacetimes Λ κ S) :
    correspondence Λ κ S ((correspondence Λ κ S).symm z) = z :=
  (correspondence Λ κ S).apply_symm_apply z

def orientation : Setoid (Spacetimes Λ κ S) :=
  Setoid.comap (solutionMap (pathScalar Λ) (pathScalar κ) (pathSource S)).symm
    (Synthetic.orientation _ _ _)

theorem orientation_iff (z w : Spacetimes Λ κ S) :
    (orientation Λ κ S).r z w ↔ z.val.1 = w.val.1 ∧ Cooriented z.val.1.val z.val.2 w.val.2 := by
  let f := solutionMap (pathScalar Λ) (pathScalar κ) (pathSource S)
  obtain ⟨z,rfl⟩ := f.surjective z
  obtain ⟨w,rfl⟩ := f.surjective w
  change (f.symm (f z)).val.1 = (f.symm (f w)).val.1 ∧
    SameFuture (f.symm (f z)).val.1.val (f.symm (f z)).val.2 (f.symm (f w)).val.2 ↔
    metrics Four M z.val.1 = metrics Four M w.val.1 ∧
    Cooriented (tensorOf z.val.1.val) (sectionOf z.val.2) (sectionOf w.val.2)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,cooriented_iff]
  apply and_congr_right
  intro h
  have hw := w.property.2.1
  rw [← h] at hw
  exact (future_eq _ z.property.1 z.property.2.1 hw).symm

def oriented : Quotient (smoothOrientation Λ κ S) ≃ Quotient (orientation Λ κ S) := by
  refine Quotient.congr (correspondence Λ κ S) ?_
  intro z w
  let f := solutionMap (pathScalar Λ) (pathScalar κ) (pathSource S)
  let i := intrinsicCorrespondence Λ κ S
  change (Synthetic.orientation _ _ _).r (i z) (i w) ↔
    (Synthetic.orientation _ _ _).r (f.symm (f (i z))) (f.symm (f (i w)))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end GR.Synthetic.Formal
