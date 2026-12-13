import representation.Signature
import metatheory.Description

-- Subformulas of the checked complement sequent.
namespace ToposProof.VectorSyntax

abbrev predTy := Ty.arr (.atom 1) .prop
abbrev endTy := Ty.arr (.atom 1) (.atom 1)

def subspace : Form (predTy :: ctx) :=
  (.bin .conj (.bin .app (.var .z) (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s .z))))))))))) (.bin .conj (.bind (.all (a := (.atom 1))) (.bind (.all (a := (.atom 1))) (.bin .imp (.bin .app (.var (.s (.s .z))) (.var (.s .z))) (.bin .imp (.bin .app (.var (.s (.s .z))) (.var .z)) (.bin .app (.var (.s (.s .z))) (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s (.s .z))))))))) (.var (.s .z))) (.var .z))))))) (.bind (.all (a := (.atom 0))) (.bind (.all (a := (.atom 1))) (.bin .imp (.bin .app (.var (.s (.s .z))) (.var .z)) (.bin .app (.var (.s (.s .z))) (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s .z)))))))))) (.var (.s .z))) (.var .z))))))))

def retract : Form (endTy :: predTy :: ctx) :=
  (.bin .conj (.bin .conj (.bind (.all (a := (.atom 1))) (.bind (.all (a := (.atom 1))) (.bin .eq (.bin .app (.var (.s (.s .z))) (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s .z)))))))))) (.var (.s .z))) (.var .z))) (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s .z)))))))))) (.bin .app (.var (.s (.s .z))) (.var (.s .z)))) (.bin .app (.var (.s (.s .z))) (.var .z)))))) (.bind (.all (a := (.atom 0))) (.bind (.all (a := (.atom 1))) (.bin .eq (.bin .app (.var (.s (.s .z))) (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .z))))))))))) (.var (.s .z))) (.var .z))) (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .z))))))))))) (.var (.s .z))) (.bin .app (.var (.s (.s .z))) (.var .z))))))) (.bin .conj (.bind (.all (a := (.atom 1))) (.bin .app (.var (.s (.s .z))) (.bin .app (.var (.s .z)) (.var .z)))) (.bind (.all (a := (.atom 1))) (.bin .imp (.bin .app (.var (.s (.s .z))) (.var .z)) (.bin .eq (.bin .app (.var (.s .z)) (.var .z)) (.var .z))))))

def retracts : Form (predTy :: ctx) := .bind .ex retract

def complements : Form (predTy :: ctx) :=
  (.bind (.ex (a := (.arr (.atom 1) .prop))) (.bin .conj (.bin .conj (.bin .app (.var .z) (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .z)))))))))))) (.bin .conj (.bind (.all (a := (.atom 1))) (.bind (.all (a := (.atom 1))) (.bin .imp (.bin .app (.var (.s (.s .z))) (.var (.s .z))) (.bin .imp (.bin .app (.var (.s (.s .z))) (.var .z)) (.bin .app (.var (.s (.s .z))) (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s .z)))))))))) (.var (.s .z))) (.var .z))))))) (.bind (.all (a := (.atom 0))) (.bind (.all (a := (.atom 1))) (.bin .imp (.bin .app (.var (.s (.s .z))) (.var .z)) (.bin .app (.var (.s (.s .z))) (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .z))))))))))) (.var (.s .z))) (.var .z)))))))) (.bin .conj (.bind (.all (a := (.atom 1))) (.bind (.ex (a := (.atom 1))) (.bind (.ex (a := (.atom 1))) (.bin .conj (.bin .conj (.bin .app (.var (.s (.s (.s (.s .z))))) (.var (.s .z))) (.bin .app (.var (.s (.s (.s .z)))) (.var .z))) (.bin .eq (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .z))))))))))) (.var (.s .z))) (.var .z)) (.var (.s (.s .z)))))))) (.bind (.all (a := (.atom 1))) (.bind (.all (a := (.atom 1))) (.bind (.all (a := (.atom 1))) (.bind (.all (a := (.atom 1))) (.bind (.all (a := (.atom 1))) (.bin .imp (.bin .conj (.bin .conj (.bin .app (.var (.s (.s (.s (.s (.s (.s .z))))))) (.var (.s (.s (.s .z))))) (.bin .app (.var (.s (.s (.s (.s (.s .z)))))) (.var (.s (.s .z))))) (.bin .eq (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .z))))))))))))) (.var (.s (.s (.s .z))))) (.var (.s (.s .z)))) (.var (.s (.s (.s (.s .z))))))) (.bin .imp (.bin .conj (.bin .conj (.bin .app (.var (.s (.s (.s (.s (.s (.s .z))))))) (.var (.s .z))) (.bin .app (.var (.s (.s (.s (.s (.s .z)))))) (.var .z))) (.bin .eq (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .z))))))))))))) (.var (.s .z))) (.var .z)) (.var (.s (.s (.s (.s .z))))))) (.bin .conj (.bin .eq (.var (.s (.s (.s .z)))) (.var (.s .z))) (.bin .eq (.var (.s (.s .z))) (.var .z)))))))))))))

def criterion : Form ctx :=
  .bind .all (.bin .imp subspace (.bin .eq retracts complements))

def required : Hyps ctx := [law_v_zero, law_v_sub, law_v_neg, law_v_comm,
  law_v_assoc, law_scale_sum, description (.atom 1) (.atom 1)]

end ToposProof.VectorSyntax
