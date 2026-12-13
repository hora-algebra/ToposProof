import metatheory.Certificate

namespace ReplayImage
open ToposProof ToposProof.Wire ToposProof.Base
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def bytes : Bytes := [84, 80, 1, 1, 4, 0, 0, 0, 0, 1, 13, 0, 0, 8, 7, 0, 1, 7, 0, 1, 0, 0, 7, 0, 1, 0, 0, 13, 0, 0, 8, 14, 0, 0, 8, 7, 0, 2, 0, 0, 0, 1, 8, 7, 0, 1, 0, 0, 0, 0, 11, 22, 3, 14, 14, 0, 0, 8, 7, 0, 2, 0, 0, 0, 1, 0, 0, 16, 7, 0, 2, 0, 0, 0, 1, 8, 7, 0, 3, 0, 0, 0, 0, 0, 0, 12, 13, 0, 0, 8, 7, 0, 3, 7, 0, 3, 0, 0, 7, 0, 3, 0, 0, 0, 0, 0, 2, 3, 13, 0, 0, 0, 0]
def statement : Statement := ⟨[(.arr (.atom 0) (.atom 0))], [(.bind (.all (a := (.atom 0))) (.bin .eq (.bin .app (.var (.s .z)) (.bin .app (.var (.s .z)) (.var .z))) (.bin .app (.var (.s .z)) (.var .z))))], (.bind (.all (a := (.atom 0))) (.bin .eq (.bind (.ex (a := (.atom 0))) (.bin .eq (.bin .app (.var (.s (.s .z))) (.var .z)) (.var (.s .z)))) (.bin .eq (.bin .app (.var (.s .z)) (.var .z)) (.var .z))))⟩

theorem accepted : accepts statement bytes = true := by rfl

theorem valid {E : Base} [Topos E] (M : Model E) :
    Included (M.premises statement.premises) (M.denote statement.goal) :=
  sound accepted M

theorem interpreted {E : Base} [Topos E] {M : Model E}
    (F : M.TheoryModel statement.premises) :
    Holds (Model.eval statement.goal F.ops) := interpret accepted F

#print axioms interpreted
end ReplayImage
