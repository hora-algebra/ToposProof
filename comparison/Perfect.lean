import comparison.Finite
import comparison.Conditions
import comparison.Fields

/-! An internal inverse is initially only locally available. The mutual
inverse equations force uniqueness after every reindexing, so the inverse
descends to the parameter sheaf. -/
namespace ToposProof.Gravity.Coordinates
open GR.Synthetic GR.Synthetic.Formal Base Model Four Labels Koszul
noncomputable section

variable {X : Sheaf}

abbrev matrixEnv (g : Hom X Four.Matrix) :=
  (environment X).cons (a := sumTy) (sumOp X) |>.cons (a := mat) g

def Perfect (g : Hom X Four.Matrix) : Prop :=
  Holds (eval Conditions.perfect (matrixEnv g))

def Inverse (g h : Hom X Four.Matrix) : Prop :=
  Holds (eval Conditions.inverse ((matrixEnv g).cons (a := mat) h))

def Symmetric (g : Hom X Four.Matrix) : Prop :=
  ∀ i j, entry₂ g i j = entry₂ g j i

def Cancels (g h : Hom X Four.Matrix) : Prop :=
  ∀ {Y : Sheaf} (s : Hom Y X) (v : Hom Y V),
    call (mul (g.comp s)) (call (mul (h.comp s)) v) = v

theorem and_eval {g : Ctx} {p q : Form g} {ρ : (model I).Env g X} :
    Holds (eval (.bin .conj p q) ρ) ↔ Holds (eval p ρ) ∧ Holds (eval q ρ) :=
  hold_meet _ _

theorem eq_eval {g : Ctx} {a : Ty} {p q : Tm g a} {ρ : (model I).Env g X} :
    Holds (eval (.bin .eq p q) ρ) ↔ eval p ρ = eval q ρ := hold_equal _ _

theorem inverse_iff (g h : Hom X Four.Matrix) :
    Inverse g h ↔ Symmetric h ∧ Cancels g h ∧ Cancels h g := by
  unfold Inverse Conditions.inverse
  rw [and_eval, and_eval]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [all_labels, eq_eval]
    rfl
  · rw [all_at]
    simp only [eq_eval]
    rfl
  · rw [all_at]
    simp only [eq_eval]
    rfl

theorem inverse_unique {g h k : Hom X Four.Matrix} (m : Inverse g h) (n : Inverse g k) :
    h = k := by
  have hm (v : Hom X V) : call (mul h) (call (mul g) v) = v :=
    ((inverse_iff g h).mp m).2.2 (E.ident X) v
  have nk (v : Hom X V) : call (mul g) (call (mul k) v) = v :=
    ((inverse_iff g k).mp n).2.1 (E.ident X) v
  have same (v : Hom X V) : call (mul h) v = call (mul k) v :=
    (congrArg (call (mul h)) (nk v).symm).trans (hm _)
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  apply Morph.ext
  intro A x
  change (entry₂ h i j).app x = (entry₂ k i j).app x
  rw [← mul_basis, ← mul_basis, same]

theorem matrix_pull {Y : Sheaf} (g : Hom X Four.Matrix) (s : Hom Y X) :
    (matrixEnv g).pull s = matrixEnv (g.comp s) := by
  apply Env.ext
  intro a v
  cases v with
  | z => rfl
  | s w => cases w <;> rfl

theorem inverse_descent (g : Hom X Four.Matrix) :
    Holds (eval (.bind .ex Conditions.inverse) (matrixEnv g)) ↔
      ∃ h : Hom X Four.Matrix, Inverse g h := by
  constructor
  · intro holds
    let p := eval Conditions.inverse ((matrixEnv g).up mat)
    have iff_inv {Y : Sheaf} (s : Hom Y X) (h : Hom Y Four.Matrix) :
        Holds (E.comp (E.pair s h) p) ↔ Inverse (g.comp s) h := by
      unfold p
      rw [eval_pair Conditions.inverse (matrixEnv g) s h, matrix_pull]
      rfl
    have total : Holds (existsP (E := E) (X := X) (A := Four.Matrix) p) := holds
    obtain ⟨h,m⟩ := describe p total (fun s y z hy hz =>
      inverse_unique ((iff_inv s y).mp hy) ((iff_inv s z).mp hz))
    exact ⟨h,(iff_inv (E.ident X) h).mp m⟩
  · rintro ⟨h, m⟩
    exact exists_here (a := mat) h m

theorem perfect_iff (g : Hom X Four.Matrix) :
    Perfect g ↔ Symmetric g ∧ ∃ h : Hom X Four.Matrix, Inverse g h := by
  unfold Perfect Conditions.perfect
  rw [and_eval, ← inverse_descent]
  apply and_congr_left'
  simp only [all_labels, eq_eval]
  rfl

#print axioms inverse_descent
#print axioms perfect_iff
end
end ToposProof.Gravity.Coordinates
