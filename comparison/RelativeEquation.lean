import comparison.SpacetimeShift
import comparison.Field

/-! Read the field equation on every plot of the product. Test both
vector slots after arbitrary pullbacks. -/
namespace ToposProof.Gravity.Relative
open GR.Synthetic GR.Synthetic.Formal Base Model Four Coordinates Koszul
noncomputable section
variable {X : Sheaf}

def Symmetric (F : Hom X ΓSpace) := ∀ {Y : Sheaf} (p : Hom Y X) (u v : Hom Y V),
  apply₂ (F.comp p) u v = apply₂ (F.comp p) v u

theorem torsion_iff (F : Hom X ΓSpace) : SymmetricConnection F ↔ Symmetric F := by
  unfold SymmetricConnection Vertical.Terms.symmetric
  rw [two_at]
  simp only [eq_eval, apply_eval, Env.pull_cons, head_eval, tail_eval]
  rfl

variable (B A : Hom X Form₂) (z l k : Hom X line) (S : Hom X Form₂)

def Einstein := ∀ {Y : Sheaf} (p : Hom Y X) (v w : Hom Y V),
  ∀ (T : Stage) (y : Y.space.obj T),
    (apply₂ (A.comp p) v w).app y +
      (l.app (p.app y) - oneHalf T * z.app (p.app y)) * (apply₂ (B.comp p) v w).app y =
        k.app (p.app y) * (apply₂ (S.comp p) v w).app y

theorem equation_iff : Equation B A z l k S ↔ Einstein B A z l k S := by
  unfold Equation Vertical.Terms.equation Einstein
  rw [two_at]
  refine forall_congr' fun Y => forall_congr' fun p => forall_congr' fun v =>
    forall_congr' fun w => ?_
  simp only [eq_eval, apply_eval, Env.pull_cons, head_eval, tail_eval, sub_eq_add_neg]
  constructor
  · intro h T y
    exact congrArg (fun f : Hom Y line => f.app y) h
  · intro h
    exact Morph.ext h

theorem residual_iff :
    Equation B A z l k S ↔ ∀ {Y : Sheaf} (p : Hom Y X) (v w : Hom Y V),
      Gravity.Equation.Zero (I := Y) (apply₂ (A.comp p) v w) (apply₂ (B.comp p) v w)
        (z.comp p) (l.comp p) (k.comp p) (apply₂ (S.comp p) v w) := by
  rw [equation_iff]
  simp only [Gravity.Equation.zero_iff, Gravity.Equation.atEach_iff]
  rfl

#print axioms torsion_iff
#print axioms equation_iff
#print axioms residual_iff
end
end ToposProof.Gravity.Relative
