import metatheory.WireProof

namespace ToposProof.Wire
open Base
universe u v

/-- The caller pins the intended sequent. An accepted parse yields evidence
of that very sequent, including all declared assumptions. -/
def decode (s : Statement) (bs : Bytes) : Option (Deriv s.premises s.goal) := do
  let (actual, rest) ← (header bs.length).run bs
  if actual = s then
    let (d, []) ← (readProof bs.length s.premises s.goal).run rest | none
    return d
  else none

def accepts (s : Statement) (bs : Bytes) : Bool := (decode s bs).isSome

variable {s : Statement} {bs : Bytes} {E : Base.{u,v}} [Topos E] {M : Model E}

def checked (ok : accepts s bs = true) : Deriv s.premises s.goal :=
  (decode s bs).get ok

theorem sound (ok : accepts s bs = true) (M : Model E) :
    Included (M.premises s.premises) (M.denote s.goal) :=
  (checked ok).inclusion M

theorem interpret (ok : accepts s bs = true) (F : M.TheoryModel s.premises) :
    Holds (Model.eval s.goal F.ops) := (checked ok).in_model F

#print axioms sound
#print axioms interpret
end ToposProof.Wire
