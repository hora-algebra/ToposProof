import metatheory.Erasure

/-! Linking open packets without adding any rules to the calculus.
Append hypotheses behind all de Bruijn positions, including underneath
term and proof binders. Then use implication introduction and modus ponens
to feed a derivation of each input to the checked packet. -/
namespace ToposProof
namespace Link
noncomputable section
variable {g : Ctx} {H : Hyps g} {p : Form g}

theorem lookup_append {i : Nat} (h : lookup H i = some p) (K : Hyps g) :
    lookup (H ++ K) i = some p := by
  induction H generalizing i with
  | nil => cases i <;> cases h
  | cons a as ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih h

theorem shift_append (a : Ty) (H K : Hyps g) :
    shift a (H ++ K) = shift a H ++ shift a K := List.map_append

def append (d : Deriv H p) (K : Hyps g) : Deriv (H ++ K) p := by
  induction d with
  | hyp n h => exact .hyp n (lookup_append h K)
  | truth => exact .truth
  | absurd _ ih => exact .absurd (ih K)
  | intro _ ih => exact .intro (ih K)
  | mp _ _ f x => exact .mp (f K) (x K)
  | both _ _ x y => exact .both (x K) (y K)
  | first _ ih => exact .first (ih K)
  | second _ ih => exact .second (ih K)
  | left _ ih => exact .left (ih K)
  | right _ ih => exact .right (ih K)
  | cases _ _ _ s x y => exact .cases (s K) (x K) (y K)
  | gen _ ih =>
    apply Deriv.gen
    rw [shift_append]
    exact ih _
  | inst x _ ih => exact .inst x (ih K)
  | witness x _ ih => exact .witness x (ih K)
  | unpack _ _ s t =>
    apply Deriv.unpack (s K)
    rw [shift_append]
    exact t _
  | refl => exact .refl
  | rewrite q _ _ x y => exact .rewrite q (x K) (y K)
  | beta => exact .beta
  | projL => exact .projL
  | projR => exact .projR
  | eta => exact .eta
  | unique => exact .unique
  | ext _ ih =>
    apply Deriv.ext
    rw [shift_append]
    exact ih _
  | iff _ _ x y => exact .iff (x K) (y K)

def closeForm : Hyps g → Form g → Form g
  | [], p => p
  | q :: qs, p => closeForm qs (.bin .imp q p)

variable {K : Hyps g}

def discharge (d : Deriv K p) : Deriv [] (closeForm K p) := by
  induction K generalizing p with
  | nil => exact d
  | cons q qs ih => exact ih (.intro d)

inductive Inputs (H : Hyps g) : Hyps g → Type where
  | nil : Inputs H []
  | cons {p : Form g} {K : Hyps g} : Deriv H p → Inputs H K → Inputs H (p :: K)

def supply (args : Inputs H K) (d : Deriv H (closeForm K p)) : Deriv H p := by
  induction args generalizing p with
  | nil => exact d
  | cons x _ ih => exact .mp (ih d) x

def cut (d : Deriv K p) (args : Inputs H K) : Deriv H p :=
  supply args (append (discharge d) H)

end
end Link

noncomputable section

def Wire.Witness.link {s : Wire.Statement} {bs : Wire.Bytes} {H : Hyps s.context}
    (w : Wire.Witness s bs) (args : Link.Inputs H s.premises) : Deriv H s.goal :=
  Link.cut w.proof args

#print axioms Link.append
#print axioms Wire.Witness.link
end
end ToposProof
