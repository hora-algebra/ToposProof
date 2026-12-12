import GR.ClassicalChange

/-!
# Naturality of the comparison of solution spaces

The ordinary data move by the smooth pullbacks computed in
SmoothTransfer and ClassicalChange. The two routes around the comparison
square agree as functions. We include both the observer-marked and
time-oriented versions.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open scoped ContDiff Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M] [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (Four → ℝ) N] [IsManifold 𝓘(ℝ, Four → ℝ) ∞ N]
  (e : LocalEquiv (glued Four M) (glued Four N))

def ordinaryScalar : Scalar (glued Four M) ≃ (Ordinary M).Scalar :=
  (globalScalars Four M).trans (presentation Four M).scalar.symm

def scalarAlong : (Ordinary N).Scalar ≃ (Ordinary M).Scalar :=
  ordinaryScalar.symm.trans ((scalarTransfer e).trans ordinaryScalar)

def sourceAlong : (Ordinary N).Tensor ≃ (Ordinary M).Tensor :=
  (ordinaryBilinear Four N).symm.trans ((sourceTransfer e).trans (ordinaryBilinear Four M))

def metricAlong : (Ordinary N).Geometry ≃ (Ordinary M).Geometry :=
  (ordinaryMetric Four N).symm.trans ((metricTransfer e).trans (ordinaryMetric Four M))

def vectorAlong : (Ordinary N).Vector ≃ (Ordinary M).Vector :=
  ordinaryField.symm.trans ((vectorTransfer e).trans ordinaryField)

variable (Λ κ : (Ordinary N).Scalar) (S : (Ordinary N).Tensor)

theorem scalar_commutes : pathScalar (scalarAlong e Λ) = scalarTransfer e (pathScalar Λ) :=
  ordinaryScalar.symm_apply_apply _

theorem source_commutes : pathSource (sourceAlong e S) = sourceTransfer e (pathSource S) :=
  (ordinaryBilinear Four M).symm_apply_apply _

private theorem identify_solution {X : Space.{0}} {l l' k k' : Scalar X} {s s' : Bilinear X}
    (el : l = l') (ek : k = k') (es : s = s')
    (z : MetricTensor X × VectorField X) :
    (LorentzSignature z.1.val ∧ Observer z.1.val z.2 ∧ Einstein z.1 l k s) ↔
    (LorentzSignature z.1.val ∧ Observer z.1.val z.2 ∧ Einstein z.1 l' k' s') := by
  rw [el,ek,es]

def naturalTransfer :
    EinsteinSpacetimes (pathScalar Λ) (pathScalar κ) (pathSource S) ≃
      EinsteinSpacetimes (pathScalar (scalarAlong e Λ)) (pathScalar (scalarAlong e κ))
        (pathSource (sourceAlong e S)) :=
  (transfer e _ _ _).trans ((Equiv.refl _).subtypeEquiv
    (identify_solution (scalar_commutes e Λ).symm (scalar_commutes e κ).symm (source_commutes e S).symm))

def ordinaryTransfer :
    SmoothSpacetimes Λ κ S ≃
      SmoothSpacetimes (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S) :=
  (intrinsicCorrespondence Λ κ S).trans
    ((naturalTransfer e Λ κ S).trans (intrinsicCorrespondence _ _ _).symm)

theorem ordinary_transfer_value (z : SmoothSpacetimes Λ κ S) :
    (ordinaryTransfer e Λ κ S z).val = (metricAlong e z.val.1,vectorAlong e z.val.2) := rfl

theorem naturality (z : SmoothSpacetimes Λ κ S) :
    intrinsicCorrespondence _ _ _ (ordinaryTransfer e Λ κ S z) =
      naturalTransfer e Λ κ S (intrinsicCorrespondence Λ κ S z) :=
  (intrinsicCorrespondence _ _ _).apply_symm_apply _

def naturalOrientation :
    OrientedSpacetimes (pathScalar Λ) (pathScalar κ) (pathSource S) ≃
      OrientedSpacetimes (pathScalar (scalarAlong e Λ)) (pathScalar (scalarAlong e κ))
        (pathSource (sourceAlong e S)) := by
  refine Quotient.congr (naturalTransfer e Λ κ S) ?_
  intro z w
  rw [orientation_iff,orientation_iff]
  exact and_congr ((metricTransfer e).apply_eq_iff_eq).symm (cooriented_transfer e _ _ _)

def ordinaryOrientedTransfer :
    Quotient (smoothOrientation Λ κ S) ≃
      Quotient (smoothOrientation (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S)) :=
  (orientedCorrespondence Λ κ S).trans
    ((naturalOrientation e Λ κ S).trans (orientedCorrespondence _ _ _).symm)

theorem naturality_oriented (z : Quotient (smoothOrientation Λ κ S)) :
    orientedCorrespondence _ _ _ (ordinaryOrientedTransfer e Λ κ S z) =
      naturalOrientation e Λ κ S (orientedCorrespondence Λ κ S z) :=
  (orientedCorrespondence _ _ _).apply_symm_apply _

end GR.Synthetic.Spacetime
