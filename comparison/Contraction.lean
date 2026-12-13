import comparison.Curvature

/-! Both traces and the Einstein tensor. The raising operation on the first
slot initially yields the transposed weights. Symmetry justifies the swap. -/
namespace ToposProof.Gravity.Coordinates
open GR.Synthetic GR.Synthetic.Formal Base Model Four Labels Koszul
noncomputable section
variable {X : Sheaf} {A : Stage}

abbrev pairTy := Ty.arr vec sumTy

def ric (C : Hom X Rate) : Hom X Form₂ :=
  eval Components.ric ((environment X).cons (a := sumTy) (sumOp X)
    |>.cons (a := mat) (axes X) |>.cons (a := rateTy) C)

def scalar (h : Hom X Four.Matrix) (T : Hom X Form₂) : Hom X line :=
  eval Components.scalar ((environment X).cons (a := sumTy) (sumOp X)
    |>.cons (a := mat) (axes X) |>.cons (a := dual) (mul h) |>.cons (a := pairTy) T)

def value (ric metric z Λ : Hom X line) : Hom X line :=
  eval Components.value ((environment X).cons (a := r) ric |>.cons (a := r) metric
    |>.cons (a := r) z |>.cons (a := r) Λ)

abbrev matrixOf (T : Hom X Form₂) (i j : K) := apply₂ T (axis X i) (axis X j)

theorem ric_apply (C : Hom X Rate) (v w : Hom X V) (x : X.space.obj A) :
    (apply₂ (ric C) v w).app x = ∑ i : K, (read (apply₃ C (axis X i) w v) i).app x := by
  unfold apply₂ ric Components.ric
  simp only [beta, apply_eval, head_eval, tail_eval, sum_app]
  apply Finset.sum_congr rfl
  intro i _
  unfold read
  simp only [beta, apply_eval, head_eval, tail_eval]
  rfl

theorem ric_basis (C : Hom X Rate) (i j : K) (x : X.space.obj A) :
    (matrixOf (ric C) i j).app x = ∑ a : K, (component C a i a j).app x :=
  ric_apply C _ _ _

theorem scalar_apply (h : Hom X Four.Matrix) (T : Hom X Form₂) (x : X.space.obj A) :
    (scalar h T).app x =
      ∑ i : K, ∑ j : K, (entry₂ h i j).app x * (matrixOf T j i).app x := by
  unfold scalar Components.scalar
  simp only [apply_eval, head_eval, tail_eval, sum_app]
  apply Finset.sum_congr rfl
  intro i _
  unfold read
  simp only [beta, apply_eval, head_eval, tail_eval]
  change (read (call (mul h) _) i).app x = _
  rw [mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  unfold read
  rw [beta]
  rfl

theorem scalar_symm (h : Hom X Four.Matrix) (T : Hom X Form₂) (x : X.space.obj A)
    (symm : ∀ i j, (entry₂ h i j).app x = (entry₂ h j i).app x) :
    (scalar h T).app x =
      ∑ i : K, ∑ j : K, (entry₂ h i j).app x * (matrixOf T i j).app x := by
  rw [scalar_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· * (matrixOf T i j).app x) (symm j i)

theorem value_apply (ric metric z Λ : Hom X line) (x : X.space.obj A) :
    (value ric metric z Λ).app x =
      ric.app x + (Λ.app x - oneHalf A * z.app x) * metric.app x := by
  rw [sub_eq_add_neg]
  rfl

#print axioms ric_basis
#print axioms scalar_symm
#print axioms value_apply
end
end ToposProof.Gravity.Coordinates
