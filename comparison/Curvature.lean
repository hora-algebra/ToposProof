import comparison.Connection

/-! Curvature of the specified connection and jet. Indices (i,j,b,a) below
record the ordered square, transported vector and output, in that order. -/
namespace ToposProof.Gravity.Coordinates
open GR.Synthetic GR.Synthetic.Formal Base Model Four Labels Koszul
noncomputable section
variable {X : Sheaf} {A : Stage}

abbrev Table := Power K Cube
abbrev rateTy := Ty.arr vec ΓType
abbrev apply₂ {Y : Sheaf} (F : Hom X (functions V (functions V Y))) (u v : Hom X V) :=
  call (call F u) v
abbrev apply₃ (F : Hom X Rate) (u v w : Hom X V) := call (apply₂ F u v) w
abbrev entry₄ (D : Hom X Table) (i j b a : K) := entry₃ (read D i) j b a

def rates (D : Hom X Table) : Hom X Rate :=
  eval Components.rates ((environment X).cons (a := sumTy) (sumOp X)
    |>.cons (a := .arr j jet) D)

def curve (G : Hom X ΓSpace) (P : Hom X Rate) : Hom X Rate :=
  eval Components.curve ((environment X).cons (a := ΓType) G
    |>.cons (a := rateTy) P)

theorem rates_apply (D : Hom X Table) (u v w : Hom X V) (a : K) (x : X.space.obj A) :
    (read (apply₃ (rates D) u v w) a).app x =
      ∑ i : K, (read u i).app x * (read (apply₂ (extension (read D i)) v w) a).app x := by
  unfold apply₃ apply₂ read rates Components.rates
  simp only [beta, apply_eval, head_eval, tail_eval, sum_app]
  apply Finset.sum_congr rfl
  intro i _
  unfold read
  rw [beta]
  simp only [apply_eval, head_eval, tail_eval]
  rw [beta]
  simp only [apply_eval, head_eval, tail_eval]
  rw [beta]
  rfl

theorem curve_apply (G : Hom X ΓSpace) (P : Hom X Rate)
    (u v w : Hom X V) (a : K) (x : X.space.obj A) :
    (read (apply₃ (curve G P) u v w) a).app x =
      (read (apply₃ P u v w) a).app x - (read (apply₃ P v u w) a).app x +
      ((read (apply₂ G u (apply₂ G v w)) a).app x -
       (read (apply₂ G v (apply₂ G u w)) a).app x) := by
  unfold apply₃ apply₂ read curve Components.curve
  rw [beta, beta, beta, beta]
  simp only [sub_eq_add_neg]
  rfl

theorem rates_basis (D : Hom X Table) (i j b a : K) (x : X.space.obj A) :
    (read (apply₃ (rates D) (axis X i) (axis X j) (axis X b)) a).app x =
      (entry₄ D i j b a).app x := by
  rw [rates_apply]
  simp [axis_entry, ite_mul, apply₂, extension_basis, entry₄]

theorem compose_basis (C : Hom X Cube) (i j b a : K) (x : X.space.obj A) :
    (read (apply₂ (extension C) (axis X i)
      (apply₂ (extension C) (axis X j) (axis X b))) a).app x =
      ∑ k : K, (entry₃ C i k a).app x * (entry₃ C j b k).app x := by
  rw [apply₂, extension_left]
  apply Finset.sum_congr rfl
  intro k _
  rw [apply₂, extension_basis, mul_comm]

abbrev component (C : Hom X Rate) (a b i j : K) :=
  read (apply₃ C (axis X i) (axis X j) (axis X b)) a

theorem curve_basis (C : Hom X Cube) (D : Hom X Table) (a b i j : K) (x : X.space.obj A) :
    (component (curve (extension C) (rates D)) a b i j).app x =
      (entry₄ D i j b a).app x - (entry₄ D j i b a).app x +
      ∑ k : K, ((entry₃ C i k a).app x * (entry₃ C j b k).app x -
                (entry₃ C j k a).app x * (entry₃ C i b k).app x) := by
  rw [component, curve_apply, rates_basis, rates_basis, compose_basis, compose_basis,
    Finset.sum_sub_distrib]

#print axioms curve_apply
#print axioms curve_basis
end
end ToposProof.Gravity.Coordinates
