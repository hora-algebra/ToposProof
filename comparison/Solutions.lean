import comparison.Field
import GR.SheafCorrespondence

/-! Einstein solutions for the interpreted ToposProof equation. The metric and
observer vary. Both scalar couplings and the source are held fixed. Each
metric has canonical auxiliary fields on the sheaf of smooth plots. -/
namespace ToposProof.Gravity.Equation
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime
open scoped ContDiff Manifold
noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]

def canonical (G : MetricField (glued Four M)) : Geometry G :=
  (uniqueGeometry G).default

theorem determined {G : MetricField (glued Four M)} (d : Geometry G) :
    d = canonical G :=
  (uniqueGeometry G).uniq d

variable (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor)

def EquationAt (G : MetricField (glued Four M)) : Prop :=
  OnPairs (canonical G).ricci G.val (canonical G).scalar
    (functionOf (pathScalar Λ)) (functionOf (pathScalar κ)) (tensorOf (pathSource S))

theorem equationAt_iff (G : MetricField (glued Four M)) :
    EquationAt Λ κ S G ↔ Formal.Einstein G
      (functionOf (pathScalar Λ)) (functionOf (pathScalar κ)) (tensorOf (pathSource S)) := by
  rw [← einstein_iff]
  constructor
  · intro h
    exact ⟨canonical G, h⟩
  · rintro ⟨d, h⟩
    rw [determined d] at h
    exact h

def Models :=
  {z : MetricField (glued Four M) × Formal.Section (glued Four M) //
    Formal.Lorentz z.1.val ∧ Formal.Observer z.1.val z.2 ∧ EquationAt Λ κ S z.1}

def toPlots : Models Λ κ S ≃ Spacetimes Λ κ S :=
  Equiv.subtypeEquivRight fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (equationAt_iff Λ κ S _))

def compare : SmoothSpacetimes Λ κ S ≃ Models Λ κ S :=
  (Formal.correspondence Λ κ S).trans (toPlots Λ κ S).symm

theorem agrees (z : SmoothSpacetimes Λ κ S) :
    toPlots Λ κ S (compare Λ κ S z) = Formal.correspondence Λ κ S z :=
  (toPlots Λ κ S).apply_symm_apply _

theorem smooth_roundtrip (z : SmoothSpacetimes Λ κ S) :
    (compare Λ κ S).symm (compare Λ κ S z) = z :=
  (compare Λ κ S).symm_apply_apply z

theorem model_roundtrip (z : Models Λ κ S) :
    compare Λ κ S ((compare Λ κ S).symm z) = z :=
  (compare Λ κ S).apply_symm_apply z

def orientation : Setoid (Models Λ κ S) :=
  Setoid.comap (toPlots Λ κ S) (Formal.orientation Λ κ S)

theorem orientation_iff (z w : Models Λ κ S) :
    (orientation Λ κ S).r z w ↔ z.val.1 = w.val.1 ∧
      Formal.Cooriented z.val.1.val z.val.2 w.val.2 :=
  Formal.orientation_iff Λ κ S (toPlots Λ κ S z) (toPlots Λ κ S w)

def plotQuotient : Quotient (orientation Λ κ S) ≃ Quotient (Formal.orientation Λ κ S) :=
  Quotient.congr (toPlots Λ κ S) (fun _ _ => Iff.rfl)

def oriented : Quotient (smoothOrientation Λ κ S) ≃ Quotient (orientation Λ κ S) :=
  (Formal.oriented Λ κ S).trans (plotQuotient Λ κ S).symm

theorem oriented_agrees (z : SmoothSpacetimes Λ κ S) :
    oriented Λ κ S (Quotient.mk _ z) = Quotient.mk _ (compare Λ κ S z) := rfl

#print axioms equationAt_iff
#print axioms compare
#print axioms agrees
#print axioms smooth_roundtrip
#print axioms model_roundtrip
#print axioms orientation_iff
#print axioms oriented_agrees
end
end ToposProof.Gravity.Equation
