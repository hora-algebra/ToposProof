import GR.LocalInfinitesimal
import gravity.Local
import gravity.Scalar

/-! Separation in the same syntax as the positive KL theorem. -/
namespace ToposProof.Gravity.Scalar
open GR.Synthetic GR.Synthetic.Formal Base Model
noncomputable section

def testZero : Form (r :: ctx) :=
  .bin .eq (.var .z) (.var (.s (.s (.s (.s (.s (.s .z)))))))

def decidableZero : Form ctx :=
  .bind .all (.bin .disj testZero (.bin .imp testZero (.lit .bot)))

abbrev generic : model.Env (r :: ctx) line :=
  (ops.pull (E.bang line)).cons (a := r) (E.ident line)

theorem zero_test : meaning (eval testZero generic) = zeroP := by
  apply Predicate.ext
  intro A x
  exact forces_equal (X := line) (Y := line) (E.ident line) (zero.comp (E.bang line)) x

theorem implication {X : Sheaf} (p q : E.Pred X) :
    meaning (imply p q) = Predicate.implies (meaning p) (meaning q) :=
  Predicate.ext fun _ x => forces_imply p q x

theorem excluded_middle_invalid : ¬ Law decidableZero := by
  intro h
  have h' := all_at.mp h (E.bang line) (E.ident line)
  let p := eval testZero generic
  change Holds (Base.join p (imply p (E.bottom line))) at h'
  have meaning' : meaning (Base.join p (imply p (E.bottom line))) =
      disj zeroP (negation zeroP) := by
    rw [meaning_join, implication, meaning_bottom, show meaning p = zeroP from zero_test]
    rfl
  apply Formal.excluded_middle_fails
  intro A x
  rw [← meaning']
  exact (holds_iff _).mp h' A (inc.app x)

theorem no_decision_proof : ¬ Nonempty (Deriv laws decidableZero) :=
  fun ⟨proof⟩ => excluded_middle_invalid (proof.sound model ops all_valid)

#print axioms no_decision_proof
end
end ToposProof.Gravity.Scalar
