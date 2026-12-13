import comparison.Coordinates
import comparison.CoordinateSyntax

/-! Evaluation of the internal matrix action and the metric pairing. -/
namespace ToposProof.Gravity.Coordinates
open GR.Synthetic GR.Synthetic.Formal Base Model Four Labels Koszul
noncomputable section
variable {X : Sheaf} {A : Stage}

abbrev vec := Ty.arr j r
abbrev sumTy := Ty.arr vec r
abbrev jet := Ty.arr j mat
abbrev dual := Ty.arr vec vec
abbrev EndV := functions V V
abbrev Form₂ := functions V (functions V line)
abbrev Cube := Power K Four.Matrix

def environment (X : Sheaf) := (ops I).pull (E.bang X)

def plusFour (X : Sheaf) : Hom X (functions V line) :=
  eval Components.addFour ((environment X).cons (a := j) (fixed X 0)
    |>.cons (a := j) (fixed X 1) |>.cons (a := j) (fixed X 2)
    |>.cons (a := j) (fixed X 3))

theorem plusFour_apply (v : Hom X V) (x : X.space.obj A) :
    (call (plusFour X) v).app x = ((read v 0).app x + (read v 1).app x) +
                                  ((read v 2).app x + (read v 3).app x) := by
  unfold plusFour Components.addFour
  rw [beta]
  rfl

theorem apply_eval {a b : Ty} {g : Ctx} (f : Tm g (.arr a b)) (v : Tm g a)
    (ρ : (model I).Env g X) : eval (.bin .app f v) ρ = call (eval f ρ) (eval v ρ) := rfl

theorem head_eval {a : Ty} {g : Ctx} (ρ : (model I).Env g X)
    (v : Hom X ((model I).obj a)) : eval (.var .z) (ρ.cons (a := a) v) = v := rfl

theorem tail_eval {a b : Ty} {g : Ctx} (ρ : (model I).Env g X)
    (v : Hom X ((model I).obj a)) (i : Var g b) :
    eval (.var (.s i)) (ρ.cons (a := a) v) = eval (.var i) ρ := rfl

def mul (g : Hom X Four.Matrix) : Hom X EndV :=
  eval Components.matrix ((environment X).cons (a := sumTy) (sumOp X)
    |>.cons (a := mat) g)

def form (g : Hom X Four.Matrix) : Hom X Form₂ :=
  eval Components.pair ((environment X).cons (a := sumTy) (sumOp X)
    |>.cons (a := mat) g)

abbrev entry₂ (g : Hom X Four.Matrix) (i k : K) := read (read g i) k

theorem mul_apply (g : Hom X Four.Matrix) (v : Hom X V) (i : K) (x : X.space.obj A) :
    (read (call (mul g) v) i).app x =
      ∑ k : K, (entry₂ g i k).app x * (read v k).app x := by
  unfold read mul Components.matrix
  simp only [beta, apply_eval, head_eval, tail_eval, sum_app]
  apply Finset.sum_congr rfl
  intro k _
  unfold read
  rw [beta]
  rfl

theorem four_eq_sum (X : Sheaf) : plusFour X = sumOp X := by
  apply exp_ext (E := E) (X := X) (A := V) (B := line)
  intro Y s v
  have eq : E.comp s (plusFour X) = plusFour Y := by
    unfold plusFour
    rw [reindex]
    rfl
  rw [eq]
  change call (plusFour Y) v = call (sumOp Y) v
  apply Morph.ext
  intro A x
  rw [plusFour_apply, sum_app, Fin.sum_univ_four, ← add_assoc]

theorem form_apply (g : Hom X Four.Matrix) (u v : Hom X V) (x : X.space.obj A) :
    (call (call (form g) u) v).app x =
      ∑ i : K, (read u i).app x * (read (call (mul g) v) i).app x := by
  unfold form Components.pair
  simp only [beta, apply_eval, head_eval, tail_eval, sum_app]
  apply Finset.sum_congr rfl
  intro i _
  unfold read
  rw [beta]
  rfl

theorem mul_basis (g : Hom X Four.Matrix) (i j : K) (x : X.space.obj A) :
    (read (call (mul g) (axis X j)) i).app x = (entry₂ g i j).app x := by
  rw [mul_apply]
  simp [axis_entry, mul_ite]

theorem form_basis (g : Hom X Four.Matrix) (i j : K) (x : X.space.obj A) :
    (call (call (form g) (axis X i)) (axis X j)).app x = (entry₂ g i j).app x := by
  rw [form_apply]
  simp [axis_entry, ite_mul, mul_basis]

#print axioms four_eq_sum
#print axioms form_basis
end
end ToposProof.Gravity.Coordinates
