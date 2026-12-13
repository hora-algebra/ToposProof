import metatheory.Description

namespace DescriptionExample
open ToposProof ToposProof.Wire ToposProof.Base
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def bytes : Bytes := [84, 80, 1, 0, 2, 13, 4, 0, 0, 4, 0, 1, 2, 11, 9, 13, 0, 0, 14, 0, 1, 7, 7, 0, 2, 0, 1, 0, 0, 13, 0, 0, 13, 0, 1, 13, 0, 1, 11, 7, 7, 0, 3, 0, 2, 0, 1, 11, 7, 7, 0, 3, 0, 2, 0, 0, 8, 0, 1, 0, 0, 14, 4, 0, 0, 0, 1, 13, 0, 0, 7, 7, 0, 2, 0, 0, 7, 0, 1, 0, 0, 13, 4, 0, 1, 4, 0, 0, 2, 11, 9, 13, 0, 1, 14, 0, 0, 7, 7, 0, 2, 0, 1, 0, 0, 2, 14, 4, 0, 1, 0, 0, 13, 0, 1, 7, 7, 0, 2, 0, 0, 7, 0, 1, 0, 0, 13, 4, 0, 0, 4, 0, 1, 2, 11, 9, 13, 0, 0, 14, 0, 1, 7, 7, 0, 2, 0, 1, 0, 0, 13, 0, 0, 13, 0, 1, 13, 0, 1, 11, 7, 7, 0, 3, 0, 2, 0, 1, 11, 7, 7, 0, 3, 0, 2, 0, 0, 8, 0, 1, 0, 0, 14, 4, 0, 0, 0, 1, 13, 0, 0, 7, 7, 0, 2, 0, 0, 7, 0, 1, 0, 0, 0, 0]
def statement : Statement := ⟨[], [(.bind (.all (a := (.arr (.atom 0) (.arr (.atom 1) .prop)))) (.bin .imp (.bin .conj (.bind (.all (a := (.atom 0))) (.bind (.ex (a := (.atom 1))) (.bin .app (.bin .app (.var (.s (.s .z))) (.var (.s .z))) (.var .z)))) (.bind (.all (a := (.atom 0))) (.bind (.all (a := (.atom 1))) (.bind (.all (a := (.atom 1))) (.bin .imp (.bin .app (.bin .app (.var (.s (.s (.s .z)))) (.var (.s (.s .z)))) (.var (.s .z))) (.bin .imp (.bin .app (.bin .app (.var (.s (.s (.s .z)))) (.var (.s (.s .z)))) (.var .z)) (.bin .eq (.var (.s .z)) (.var .z)))))))) (.bind (.ex (a := (.arr (.atom 0) (.atom 1)))) (.bind (.all (a := (.atom 0))) (.bin .app (.bin .app (.var (.s (.s .z))) (.var .z)) (.bin .app (.var (.s .z)) (.var .z))))))), (.bind (.all (a := (.arr (.atom 1) (.arr (.atom 0) .prop)))) (.bin .imp (.bin .conj (.bind (.all (a := (.atom 1))) (.bind (.ex (a := (.atom 0))) (.bin .app (.bin .app (.var (.s (.s .z))) (.var (.s .z))) (.var .z)))) (.lit .top)) (.bind (.ex (a := (.arr (.atom 1) (.atom 0)))) (.bind (.all (a := (.atom 1))) (.bin .app (.bin .app (.var (.s (.s .z))) (.var .z)) (.bin .app (.var (.s .z)) (.var .z)))))))], (.bind (.all (a := (.arr (.atom 0) (.arr (.atom 1) .prop)))) (.bin .imp (.bin .conj (.bind (.all (a := (.atom 0))) (.bind (.ex (a := (.atom 1))) (.bin .app (.bin .app (.var (.s (.s .z))) (.var (.s .z))) (.var .z)))) (.bind (.all (a := (.atom 0))) (.bind (.all (a := (.atom 1))) (.bind (.all (a := (.atom 1))) (.bin .imp (.bin .app (.bin .app (.var (.s (.s (.s .z)))) (.var (.s (.s .z)))) (.var (.s .z))) (.bin .imp (.bin .app (.bin .app (.var (.s (.s (.s .z)))) (.var (.s (.s .z)))) (.var .z)) (.bin .eq (.var (.s .z)) (.var .z)))))))) (.bind (.ex (a := (.arr (.atom 0) (.atom 1)))) (.bind (.all (a := (.atom 0))) (.bin .app (.bin .app (.var (.s (.s .z))) (.var .z)) (.bin .app (.var (.s .z)) (.var .z)))))))⟩

theorem accepted : accepts statement bytes = true := by rfl

theorem valid {E : Base} [Topos E] (M : Model E) :
    Included (M.premises statement.premises) (M.denote statement.goal) :=
  sound accepted M

theorem interpreted {E : Base} [Topos E] {M : Model E}
    (F : M.TheoryModel statement.premises) :
    Holds (Model.eval statement.goal F.ops) := interpret accepted F

#print axioms interpreted

def descriptions : List (Ty × Ty) := [((.atom 0), (.atom 1))]

theorem reduced {E : Base} [Topos E] {M : Model E}
    (F : M.TheoryModel (remaining descriptions statement.premises)) :
    Holds (Model.eval statement.goal F.ops) :=
  withDescriptions accepted descriptions F

#print axioms reduced
end DescriptionExample

namespace DescriptionExample
open ToposProof ToposProof.Wire

-- Even a forged extra hint cannot discharge the unrestricted choice formula.
example : (remaining [(.atom 0, .atom 1), (.atom 1, .atom 0)] statement.premises) =
    statement.premises.tail := by rfl

end DescriptionExample
