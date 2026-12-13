import comparison.Metric

/-! The Koszul term and its bilinear extension, evaluated at generalized
parameters. The three indices of a jet are (direction, row, column). -/
namespace ToposProof.Gravity.Coordinates
open GR.Synthetic GR.Synthetic.Formal Base Model Four Labels Koszul
noncomputable section
variable {X : Sheaf} {A : Stage}

abbrev ΓType := Ty.arr vec dual
abbrev ΓSpace := functions V EndV
abbrev Rate := functions V ΓSpace

def coefficients (h : Hom X Four.Matrix) (dg : Hom X Cube) : Hom X Cube :=
  eval Components.gamma ((environment X).cons (a := dual) (mul h)
    |>.cons (a := jet) dg)

def extension (C : Hom X Cube) : Hom X ΓSpace :=
  eval Components.extend ((environment X).cons (a := sumTy) (sumOp X)
    |>.cons (a := jet) C)

abbrev entry₃ (C : Hom X Cube) (i j a : K) := entry₂ (read C i) j a

abbrev oneHalf (A : Stage) : R.obj A := constants A (A.scalar (1/2))

theorem coefficient_apply (h : Hom X Four.Matrix) (dg : Hom X Cube)
    (i j a : K) (x : X.space.obj A) :
    (entry₃ (coefficients h dg) i j a).app x =
      ∑ k : K, (entry₂ h a k).app x * (oneHalf A *
        ((entry₃ dg i j k).app x + (entry₃ dg j i k).app x - (entry₃ dg k i j).app x)) := by
  unfold entry₃ entry₂ read coefficients Components.gamma
  simp only [beta, apply_eval, head_eval, tail_eval]
  change (read (call (mul h) _) a).app x = _
  rw [mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  unfold read
  rw [beta, sub_eq_add_neg]
  rfl

theorem product_apply (u v : Hom X line) (x : X.space.obj A) :
    (call (call (eval (.var (.s (.s (.s .z)))) (environment X)) u) v).app x =
    u.app x * v.app x := rfl

theorem extension_apply (C : Hom X Cube) (u v : Hom X V) (a : K) (x : X.space.obj A) :
    (read (call (call (extension C) u) v) a).app x =
      ∑ i : K, (read u i).app x *
        ∑ j : K, (read v j).app x * (entry₃ C i j a).app x := by
  unfold read extension Components.extend
  simp only [beta, apply_eval, head_eval, tail_eval, sum_app]
  apply Finset.sum_congr rfl
  intro i _
  unfold read
  simp only [beta, apply_eval, head_eval, tail_eval, product_apply, sum_app]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold read
  simp only [beta, apply_eval, head_eval, tail_eval]
  rfl

theorem extension_left (C : Hom X Cube) (i a : K) (v : Hom X V) (x : X.space.obj A) :
    (read (call (call (extension C) (axis X i)) v) a).app x =
      ∑ j : K, (read v j).app x * (entry₃ C i j a).app x := by
  rw [extension_apply]
  simp [axis_entry, ite_mul]

theorem extension_basis (C : Hom X Cube) (i j a : K) (x : X.space.obj A) :
    (read (call (call (extension C) (axis X i)) (axis X j)) a).app x =
      (entry₃ C i j a).app x := by
  rw [extension_left]
  simp [axis_entry, ite_mul]

#print axioms coefficient_apply
#print axioms extension_apply
#print axioms extension_basis

end
end ToposProof.Gravity.Coordinates
