import comparison.VariationGauge

/-! The prescribed fields under a first-order change of coordinates. Moving
their variations by the Lie derivative is pullback along the flow, for the two
scalars and for the source. Pairs of ordinary fields are determined by the
field over D that they define. -/
namespace ToposProof.Gravity.Relative.First
open GR.Synthetic GR.Synthetic.Formal GR.Smooth
open Base Model Four Coordinates Koszul Chart
open TrivSqZeroExt
open Families (Label Spacetime)
open scoped DualNumber ContDiff
noncomputable section

theorem moved_scalar (ξ : Label → SmoothFunction) (D : Prescribed) :
    cosmological (D.moved ξ).over =
      (cosmological D.over).comp (flowMap fun i => plainEquiv.symm (ξ i)) := by
  refine Eq.trans ?_ (flow_value _ _).symm
  change dual (couple _ (plainEquiv.symm (shiftScalar ξ D.Λ D.Λ'))) = _
  rw [shiftScalar_ring]
  rfl

theorem moved_coupling (ξ : Label → SmoothFunction) (D : Prescribed) :
    coupling (D.moved ξ).over =
      (coupling D.over).comp (flowMap fun i => plainEquiv.symm (ξ i)) := by
  refine Eq.trans ?_ (flow_value _ _).symm
  change dual (couple _ (plainEquiv.symm (shiftScalar ξ D.κ D.κ'))) = _
  rw [shiftScalar_ring]
  rfl

theorem moved_source (ξ : Label → SmoothFunction) (D : Prescribed) {Y : Sheaf}
    (p : Hom Y (World delta)) (a b : Hom Y V) :
    apply₂ ((source (D.moved ξ).over).comp p) a b =
      let η := fun i => plainEquiv.symm (ξ i)
      apply₂ ((source D.over).comp ((flowMap η).comp p)) (differential η p a)
        (differential η p b) :=
  moved_metric ξ ⟨D.S, D.S', fun _ => zeroFunction, fun _ => zeroFunction⟩ p a b

theorem over_injective : Function.Injective Prescribed.over := by
  intro D E h
  have a := dual.injective (congrArg cosmological h)
  have b := dual.injective (congrArg coupling h)
  have c (i j : Label) : couple (plainEquiv.symm (D.S i j)) (plainEquiv.symm (D.S' i j)) =
      couple (plainEquiv.symm (E.S i j)) (plainEquiv.symm (E.S' i j)) := by
    apply dual.injective
    have k := congrArg (fun p => matrixOf (source p) i j) h
    exact (table_basis _ i j).symm.trans (k.trans (table_basis _ i j))
  have f {x y x' y' : SmoothFunction} (e : couple (plainEquiv.symm x) (plainEquiv.symm y) =
      couple (plainEquiv.symm x') (plainEquiv.symm y')) : x = x' ∧ y = y' :=
    ⟨plainEquiv.symm.injective (congrArg TrivSqZeroExt.fst e),
      plainEquiv.symm.injective (congrArg TrivSqZeroExt.snd e)⟩
  cases D
  cases E
  simp only [Prescribed.mk.injEq]
  exact ⟨(f a).1, (f a).2, (f b).1, (f b).2, funext fun i => funext fun j => (f (c i j)).1,
    funext fun i => funext fun j => (f (c i j)).2⟩

#print axioms moved_scalar
#print axioms moved_coupling
#print axioms moved_source
#print axioms over_injective
end
end ToposProof.Gravity.Relative.First
