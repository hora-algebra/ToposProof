import comparison.Fields
import comparison.Field

/-! Compare the interpreted residual, with both contractions computed in
the chart, to the intrinsic equation on a smooth domain. -/
namespace ToposProof.Gravity.Chart
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Four Coordinates
noncomputable section

variable {U : Domain K} {g h : Array₂ U}

def holds (g h : Array₂ U) (Λ κ : Functions U) (s : Array₂ U) : Prop :=
  ∀ i j : K, Equation.Zero (I := Region U) (matrixOf (ricci g h) i j)
    (matrixOf (form (gram g)) i j) (trace g h)
    (display U Λ) (display U κ) (matrixOf (form (gram s)) i j)

theorem holds_iff (g h : Array₂ U) (Λ κ : Functions U) (s : Array₂ U) :
    holds g h Λ κ s ↔ ∀ i j : K, einstein g h Λ i j = display U (κ * s i j) := by
  unfold holds
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Equation.zero_iff, Equation.atEach_iff, metric_basis s]
  constructor
  · intro law
    apply Morph.ext
    intro A x
    rw [einstein, value_apply]
    exact law A x
  · intro law A x
    have e := congrArg (fun f : Hom (Region U) line => f.app x) law
    change (einstein g h Λ i j).app x = _ at e
    rw [einstein, value_apply] at e
    exact e

theorem field_iff (m : GR.Metric g h) (Λ κ : Functions U) (s : Array₂ U) :
    holds g h Λ κ s ↔ GR.Field g h (Patch.Ric g h) s (chartHalf U) Λ κ := by
  rw [holds_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [einstein_value m, (display U).injective.eq_iff]

theorem intrinsic_iff (m : GR.Metric g h) (Λ κ : Functions U) (s : Array₂ U) :
    holds g h Λ κ s ↔ GR.Synthetic.Einstein (Patch.metric m) Λ κ (Patch.pair s) :=
  (field_iff m Λ κ s).trans (Patch.einstein_iff m Λ κ s).symm

#print axioms intrinsic_iff
end
end ToposProof.Gravity.Chart
