import metatheory.RoundTerms

/-! Reconstruct exactly the derivation that was serialized. The result
retains the proof tree and leaves an arbitrary suffix untouched. -/
namespace ToposProof.Wire
variable {next : Read Nat} {n : Nat} {s : Bytes}
  {g : Ctx} {H : Hyps g} {p : Form g}

theorem target_self (d : Deriv H p) : target p d = pure d := by
  simp [target]

theorem target_read (d : Deriv H p) (s : Bytes) : target p d s = some (d,s) := by
  rw [target_self, pureRead]

theorem readProof_put (d : Deriv H p) (h : Room next n (putProof d s)) :
    readProofWith next n H p (putProof d s) = some (d,s) := by
  induction d generalizing n s
  all_goals rw [putProof] at h ⊢
  all_goals cases n
  all_goals try exact False.elim (Nat.not_succ_le_zero _ h.length)
  all_goals simp only [readProofWith, bindRead, h.head, Option.bind_some]
  all_goals delta proofStep
  all_goals dsimp only
  case hyp.succ i hi n =>
    simp only [Option.bind_some, bindRead, h.tail.head, dite_eq_left hi, pureRead]
  case truth.succ | refl.succ | beta.succ | projL.succ | projR.succ | eta.succ | unique.succ =>
    exact target_read _ s
  case absurd.succ ih n | intro.succ ih n | left.succ ih n | right.succ ih n |
       gen.succ ih n | ext.succ ih n =>
    simp only [Option.bind_some, bindRead, ih h.tail, target_self, pureRead]
  case both.succ ix iy n | iff.succ ix iy n =>
    simp only [Option.bind_some, bindRead, ix h.tail, iy h.tail.afterProof, target_self, pureRead]
  case first.succ ih n | second.succ ih n =>
    simp only [Option.bind_some, bindRead, formula_put _ h.tail, ih h.tail.afterTerm, pureRead]
  case mp.succ ix iy n =>
    simp only [Option.bind_some, bindRead, formula_put _ h.tail,
      ix h.tail.afterTerm, iy h.tail.afterTerm.afterProof, pureRead]
  case cases.succ ix iy iz n =>
    simp only [Option.bind_some, bindRead, formula_put _ h.tail, ix h.tail.afterTerm,
      iy h.tail.afterTerm.afterProof, iz h.tail.afterTerm.afterProof.afterProof, pureRead]
  case inst.succ ih n =>
    simp only [Option.bind_some, bindRead, formula_put _ h.tail,
      readTerm_put _ h.tail.afterTerm, expect_self,
      ih h.tail.afterTerm.afterTerm, target_self, pureRead]
  case witness.succ ih n =>
    simp only [Option.bind_some, bindRead, readTerm_put _ h.tail, expect_self,
      ih h.tail.afterTerm, target_self, pureRead]
  case unpack.succ ix iy n =>
    simp only [Option.bind_some, bindRead, formula_put _ h.tail, ix h.tail.afterTerm,
      iy h.tail.afterTerm.afterProof, pureRead]
  case rewrite.succ ix iy n =>
    simp only [Option.bind_some, bindRead, readTerm_put _ h.tail, readTerm_put _ h.tail.afterTerm,
      expect_self, formula_put _ h.tail.afterTerm.afterTerm, ix h.tail.afterTerm.afterTerm.afterTerm,
      iy h.tail.afterTerm.afterTerm.afterTerm.afterProof, target_self, pureRead]

#print axioms readProof_put
end ToposProof.Wire
