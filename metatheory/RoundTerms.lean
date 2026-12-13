import metatheory.WireBounds

/-! Round trip for typed terms, including de Bruijn indices.
Both the octet reader and the unbounded token reader are covered. -/
namespace ToposProof.Wire
variable {next : Read Nat} {n : Nat} {s : Bytes} {g : Ctx} {a : Ty}

theorem bindRead {α β : Type} (p : Read α) (k : α → Read β) (xs : Bytes) :
    (p >>= k) xs = (p xs).bind (fun y => k y.1 y.2) := rfl

theorem pureRead {α : Type} (x : α) (bs : Bytes) :
    (pure x : Read α) bs = some (x, bs) := rfl

theorem readTy_put (t : Ty) (h : Room next n (putTy t s)) :
    readTyWith next n (putTy t s) = some (t, s) := by
  induction t generalizing n s with
  | atom i =>
    rw [putTy] at h ⊢
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h.length)
    | succ n =>
      rw [readTyWith, bindRead, h.head]
      simp only [Option.bind_some, bindRead, h.tail.head, pureRead]
  | one | prop =>
    rw [putTy] at h ⊢
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h.length)
    | succ n =>
      rw [readTyWith, bindRead, h.head]
      rfl
  | prod x y ix iy | arr x y ix iy =>
    rw [putTy] at h ⊢
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h.length)
    | succ n =>
      rw [readTyWith, bindRead, h.head]
      simp only [Option.bind_some, bindRead, ix h.tail, iy h.tail.afterTy, pureRead]


theorem readVar_index (j : Var g a) :
    readVar g (indexOf j) = some ⟨a,j⟩ := by
  induction j with
  | z => rfl
  | s i ih =>
    rw [indexOf, readVar, ih]
    rfl

theorem expect_self (t : Tm g a) : expect a ⟨a,t⟩ = pure t := by
  simp [expect]

theorem readTerm_put (t : Tm g a) (h : Room next n (putTerm t s)) :
    readTermWith next n g (putTerm t s) = some (⟨a,t⟩,s) := by
  induction t generalizing n s with
  | var i =>
    rw [putTerm] at h ⊢
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h.length)
    | succ n =>
      rw [readTermWith, bindRead, h.head]
      simp only [Option.bind_some, bindRead, h.tail.head, readVar_index, pureRead]
  | lit op =>
    cases op <;> rw [putTerm] at h ⊢ <;> cases n
    all_goals first | exact False.elim (Nat.not_succ_le_zero _ h.length)
                    | rw [readTermWith, bindRead, h.head]; rfl
  | un op t ih =>
    cases op <;> rw [putTerm] at h ⊢ <;> cases n
    all_goals first | exact False.elim (Nat.not_succ_le_zero _ h.length)
                    | rw [readTermWith, bindRead, h.head]
                      simp only [Option.bind_some, bindRead, ih h.tail, pureRead]
  | bin op t v it iv =>
    cases op <;> rw [putTerm] at h ⊢ <;> cases n
    all_goals first | exact False.elim (Nat.not_succ_le_zero _ h.length)
                    | rw [readTermWith, bindRead, h.head]
                      simp only [Option.bind_some, bindRead, it h.tail, iv h.tail.afterTerm,
                        expect_self, pureRead]
  | bind op t ih =>
    cases op <;> rw [putTerm] at h ⊢ <;> cases n
    all_goals first | exact False.elim (Nat.not_succ_le_zero _ h.length)
                    | rw [readTermWith, bindRead, h.head]
                      simp only [Option.bind_some, bindRead, readTy_put _ h.tail,
                        ih h.tail.afterTy, expect_self, pureRead]


theorem formula_put (p : Form g) (h : Room next n (putTerm p s)) :
    formulaWith next n g (putTerm p s) = some (p,s) := by
  rw [formulaWith, bindRead, readTerm_put _ h]
  simp only [Option.bind_some, expect_self, pureRead]

#print axioms readTy_put
#print axioms readVar_index
#print axioms readTerm_put
#print axioms formula_put
end ToposProof.Wire
