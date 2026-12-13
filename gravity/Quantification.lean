import gravity.Forcing
import gravity.Mixed

/-! Test the quantifier in the actual serialized cancellation theorem. -/
namespace ToposProof.Gravity.Mixed
open GR.Synthetic GR.Synthetic.Formal Model Base Scalar
noncomputable section

def annihilates : Form (r :: ctx) :=
  .bind (.all (a := d)) (.bin .eq
    (.bin .app (.bin .app (.var (.s (.s (.s (.s .z)))))
      (.bin .app (.var (.s (.s (.s .z)))) (.var .z))) (.var (.s .z)))
    (.var (.s (.s (.s (.s (.s (.s (.s .z)))))))))

theorem is_premise : ReplayKL.statement.goal =
    .bind .all (.bin .imp annihilates (.bin .eq (.var .z)
      (.var (.s (.s (.s (.s (.s (.s .z))))))))) := rfl

-- Use the generic element of R as the parameter b.
abbrev premise : E.Pred line := Model.eval annihilates
  ((ops.pull (E.bang line)).cons (a := r) (E.ident line))

theorem all_extensions {A : Stage} (b : R.obj A) :
    Forces (X := line) premise b ↔
    ∀ B (u : Arrow A B) (v : Delta.obj B), inc.app v * R.map u b = 0 := by
  simp only [premise, annihilates, Model.eval, interpBind, interpBinary,
    forces_every, forces_equal]
  rfl

theorem regression :
    (∀ v : Delta.obj first.alg, inc.app v * inc.app eps = 0) ∧
    inc.app eps ≠ 0 ∧ ¬ Forces (X := line) premise (inc.app eps) :=
  ⟨single_stage, generator_nonzero T point,
    fun h => mixed_ne ((all_extensions _).mp h second.alg up eta)⟩

#print axioms is_premise
#print axioms regression
end
end ToposProof.Gravity.Mixed
