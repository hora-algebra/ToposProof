import GR.BlockEvaluation

/-!
# Coordinates of an arrow from a block

The base substitution and the images of the independent parameters
recover the whole smooth arrow. This gives the unique extension across
a restriction of the parameter open whenever its base arrow extends.
-/
noncomputable section
namespace GR.Synthetic.Formal.Block
open scoped Classical
variable (E : Block) {A B C : Stage}

def parameter (A : Stage) (i : E.Slot) : (E.extend A).ring := E.pack A 0 (GR.axis i)

theorem base_param (A : Stage) (i : E.Slot) : (E.base A).hom (E.parameter A i) = 0 :=
  E.base_pack _ _

theorem slope_param (A : Stage) (i j : E.Slot) :
    E.slope A (E.parameter A i) j = GR.axis i j := E.slope_pack _ _ _

theorem map_param (φ : Arrow A B) (i : E.Slot) :
    (E.map φ).hom (E.parameter A i) = E.parameter B i := by
  apply E.ext
  · rw [base_map,base_param,base_param,map_zero]
  · intro j
    rw [slope_map,slope_param,slope_param]
    simp [GR.axis,apply_ite φ.hom]

theorem slope_sum (s : Finset E.Slot) (u : E.Slot → (E.extend A).ring) (i : E.Slot) :
    E.slope A (∑ j ∈ s, u j) i = ∑ j ∈ s, E.slope A (u j) i := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,slope_zero]
  | @insert a s k ih => rw [Finset.sum_insert k,slope_add,ih,Finset.sum_insert k]

theorem expand (x : (E.extend A).ring) :
    x = (E.includeConst A).hom ((E.base A).hom x) +
      ∑ i, E.parameter A i * (E.includeConst A).hom (E.slope A x i) := by
  apply E.ext
  · simp [map_sum,base_const,base_param]
  · intro j
    simp [slope_add,slope_sum,slope_mul,slope_const,slope_param,base_const,GR.axis]

theorem arrow_ext {φ ψ : Arrow (E.extend A) B}
    (base : φ.comp (E.includeConst A) = ψ.comp (E.includeConst A))
    (ax : ∀ i, φ.hom (E.parameter A i) = ψ.hom (E.parameter A i)) : φ = ψ := by
  have b (x : A.ring) : φ.hom ((E.includeConst A).hom x) = ψ.hom ((E.includeConst A).hom x) :=
    congrArg (fun g => g.hom x) base
  apply Arrow.ext
  intro x
  rw [E.expand x]
  simp only [map_sum,map_mul,map_add,ax,b]

theorem joint_params (φ : Arrow (E.extend A) C) :
    JointZero (fun i => φ.hom (E.parameter A i)) := by
  intro i j
  rw [← map_mul,E.mixed_zero (E.base_param _ _) (E.base_param _ _),map_zero]

theorem eval_param (φ : Arrow B C) (t : E.Slot → C.ring) (h : JointZero t) (i : E.Slot) :
    (E.evaluate φ t h).hom (E.parameter B i) = t i := by
  change E.evalRing φ t h (E.parameter B i) = _
  simp [eval_formula,base_param,slope_param,GR.axis,apply_ite φ.hom]

theorem factor (i : Arrow A B) (φ : Arrow (E.extend A) C) (g : Arrow B C)
    (h : g.comp i = φ.comp (E.includeConst A)) :
    ∃ ψ : Arrow (E.extend B) C, ψ.comp (E.map i) = φ := by
  let t := fun j => φ.hom (E.parameter A j)
  let ψ := E.evaluate g t (E.joint_params φ)
  refine ⟨ψ,E.arrow_ext ?_ ?_⟩
  · apply Arrow.ext
    intro x
    change E.evalRing g t (E.joint_params φ) ((E.map i).hom ((E.includeConst A).hom x)) = _
    rw [map_const,eval_const]
    exact congrArg (fun w => w.hom x) h
  · intro j
    change ψ.hom ((E.map i).hom (E.parameter A j)) = _
    rw [map_param]
    exact E.eval_param g t (E.joint_params φ) j

theorem cancel (i : Arrow A B)
    (h : ∀ f g : Arrow B C, f.comp i = g.comp i → f = g)
    (φ ψ : Arrow (E.extend B) C) (eq : φ.comp (E.map i) = ψ.comp (E.map i)) : φ = ψ := by
  apply E.arrow_ext
  · apply h
    apply Arrow.ext
    intro x
    have m : φ.hom ((E.map i).hom ((E.includeConst A).hom x)) =
        ψ.hom ((E.map i).hom ((E.includeConst A).hom x)) :=
      congrArg (fun w => w.hom ((E.includeConst A).hom x)) eq
    rw [map_const] at m
    exact m
  · intro j
    rw [← E.map_param i j]
    exact congrArg (fun w => w.hom (E.parameter A j)) eq

end GR.Synthetic.Formal.Block
