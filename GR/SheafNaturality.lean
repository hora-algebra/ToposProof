import GR.SheafGeometricTransfer

/-!
# Natural comparison of solution spaces after sheafification

The action on the metric, observer, source and scalar couplings is
computed by the actual sheaf map and its internal differential.
-/
noncomputable section
namespace GR.Synthetic.Formal
open Spacetime
open scoped ContDiff Manifold
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (Four → ℝ) N]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ N]
  (e : LocalEquiv (glued Four M) (glued Four N))
  (Λ κ : (Ordinary N).Scalar) (S : (Ordinary N).Tensor)

def transfer :
    Spacetimes Λ κ S ≃ Spacetimes (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S) :=
  (solutionMap _ _ _).symm.trans ((naturalTransfer e Λ κ S).trans (solutionMap _ _ _))

theorem naturality (z : SmoothSpacetimes Λ κ S) :
    correspondence _ _ _ (ordinaryTransfer e Λ κ S z) =
      transfer e Λ κ S (correspondence Λ κ S z) := by
  simp only [correspondence,transfer,Equiv.trans_apply,
    Equiv.symm_apply_apply,Spacetime.naturality]

theorem coupling_law :
    functionOf (pathScalar (scalarAlong e Λ)) = (functionOf (pathScalar Λ)).comp (atlasIso e).hom :=
  (congrArg functionOf (scalar_commutes e Λ)).trans (scalar_pull e.toMap _)

theorem source_law :
    (tensorOf (pathSource (sourceAlong e S))).val =
      (tensorOf (pathSource S)).val.comp (along Bool (atlasIso e).hom) := by
  rw [source_commutes]
  exact source_pull e.toMap _

theorem metric_law (z : Spacetimes Λ κ S) :
    (transfer e Λ κ S z).val.1.val.val = z.val.1.val.val.comp (along Bool (atlasIso e).hom) := by
  obtain ⟨w,rfl⟩ := (solutionMap (pathScalar Λ) (pathScalar κ) (pathSource S)).surjective z
  rw [transfer,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact metric_pull e.toMap w.val.1

theorem observer_law (z : Spacetimes Λ κ S) :
    (derivative (atlasIso e).hom).comp (transfer e Λ κ S z).val.2.val =
      z.val.2.val.comp (atlasIso e).hom := by
  obtain ⟨w,rfl⟩ := (solutionMap (pathScalar Λ) (pathScalar κ) (pathSource S)).surjective z
  rw [transfer,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact vector_pull e.toMap w.val.2

def orientedTransfer :
    Quotient (orientation Λ κ S) ≃
      Quotient (orientation (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S)) := by
  refine Quotient.congr (transfer e Λ κ S) ?_
  intro z w
  obtain ⟨z,rfl⟩ := (solutionMap (pathScalar Λ) (pathScalar κ) (pathSource S)).surjective z
  obtain ⟨w,rfl⟩ := (solutionMap (pathScalar Λ) (pathScalar κ) (pathSource S)).surjective w
  rw [orientation_iff,orientation_iff]
  simp only [transfer,Equiv.trans_apply,Equiv.symm_apply_apply]
  change metrics Four N z.val.1 = metrics Four N w.val.1 ∧
    Cooriented (tensorOf z.val.1.val) (sectionOf z.val.2) (sectionOf w.val.2) ↔
    metrics Four M (metricTransfer e z.val.1) = metrics Four M (metricTransfer e w.val.1) ∧
    Cooriented (tensorOf (metricTransfer e z.val.1).val) (sectionOf (vectorTransfer e z.val.2))
      (sectionOf (vectorTransfer e w.val.2))
  rw [Equiv.apply_eq_iff_eq,Equiv.apply_eq_iff_eq,Equiv.apply_eq_iff_eq,
    cooriented_iff,cooriented_iff,cooriented_transfer e z.val.1 z.val.2 w.val.2]

theorem naturality_oriented (z : Quotient (smoothOrientation Λ κ S)) :
    oriented _ _ _ (ordinaryOrientedTransfer e Λ κ S z) =
      orientedTransfer e Λ κ S (oriented Λ κ S z) := by
  induction z using Quotient.inductionOn with
  | _ x =>
    exact congrArg (Quotient.mk _) (naturality e Λ κ S x)

end GR.Synthetic.Formal
