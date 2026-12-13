import PinnedLocal
import metatheory.LocalWitness

/-! Use the certificate in the topos of integer actions. The underlying
set of the regular action is inhabited, but has no fixed point. -/
namespace LocalExample
open ToposProof ToposProof.Base ToposProof.Actions ToposProof.Wire

def diagonal : Form [] :=
  .bind (.ex (a := .atom 0)) (.bind (.ex (a := .atom 0))
    (.bin .eq (.var (.s .z)) (.var .z)))

def expected : Statement := ⟨[], [inhabitedFormula], diagonal⟩

theorem pinned : PinnedLocal.statement = expected := rfl

def realization : translationModel.TheoryModel expected.premises where
  ops := translationModel.taut []
  laws := by
    apply Model.Satisfies.cons
    · intro p h
      contradiction
    · exact local_not_global.1

theorem local_diagonal :
    Holds (E := category integers) (X := translationModel.context [])
      (translationModel.denote diagonal) ∧
    ¬ Nonempty ((category integers).Hom (category integers).one
      (translationModel.obj (.atom 0))) :=
  ⟨PinnedLocal.interpreted realization, no_point⟩

/-- Keep the label and premise, change both the goal and the proof. The
new certificate is valid in isolation. It fails against the pinned goal. -/
def easier : Statement := ⟨[], [inhabitedFormula], inhabitedFormula⟩
def alt : Deriv easier.premises easier.goal := .hyp 0 rfl

theorem swapped :
    Wide.decode PinnedLocal.key easier (Wide.encode PinnedLocal.key easier alt) = some alt ∧
    Wide.decode PinnedLocal.key expected (Wide.encode PinnedLocal.key easier alt) = none :=
  ⟨Wide.roundTrip _ _ _, Wide.wrong _ _ _ _ _ (Or.inr (by decide))⟩

#print axioms local_diagonal
#print axioms swapped
end LocalExample
