import metatheory.PresheafLogic
import representation.Models
import representation.ScalarLine

/-! Actual failure of the internal rank-one splitting assertion on a free
path category with at least one arrow. This is stronger than the absence
of a chosen global section. -/
namespace ToposProof.Representations.Scalar
open Presheaf Base Model Operations
noncomputable section
variable (K : Type) [Field K] (C : Small.{0})

abbrev model : Model (category C) := ⟨fun _ => const C K⟩
abbrev ctx := [op r r r, op r r r, Ty.arr r r, r, r]

def ops : (model K C).Env ctx (category C).one :=
  ((model K C).taut []).cons (a := r) (point C (0 : K))
  |>.cons (a := r) (point C (1 : K))
  |>.cons (a := .arr r r) (named (negMap C K))
  |>.cons (a := op r r r) (named₂ (binaryMap C (· * · : K → K → K)))
  |>.cons (a := op r r r) (named₂ (binaryMap C (· + · : K → K → K)))

def fieldModel : (model K C).TheoryModel ScalarLine.statement.premises where
  ops := ops K C
  laws := by
    let A := (Linear.constant C K K).symbols
    unfold ScalarLine.statement
    dsimp only
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact A.nontrivial_valid
    rcases List.mem_cons.mp h with rfl | h
    · exact A.mul_one_valid
    rcases List.mem_cons.mp h with rfl | h
    · exact A.mul_comm_valid
    rcases List.mem_cons.mp h with rfl | h
    · exact A.field_valid
    rcases List.mem_cons.mp h with rfl | h
    · exact A.dist_valid
    rcases List.mem_cons.mp h with rfl | h
    · exact A.add_zero_valid
    rcases List.mem_cons.mp h with rfl | h
    · exact A.add_neg_valid
    rcases List.mem_cons.mp h with rfl | h
    · exact A.add_assoc_valid
    cases h

def reducible : Form ctx :=
  match ScalarLine.statement.goal with
  | .bin (.eq (a := .prop)) p _ => p
  | _ => .lit .bot

-- Pins the connective, left side and full right side of the checked packet.
theorem conclusion : ScalarLine.statement.goal = .bin .eq reducible em := rfl

theorem interpretation :
    eval reducible (ops K C) = eval em (ops K C) := by
  apply (hold_equal _ _).mp
  exact ScalarLine.interpreted (fieldModel K C)

variable {Q : Type} [Quiver.{0} Q] {i j : Q}

def positive (i : Q) : Sieve (C := pathSite Q) i where
  mem p := 0 < Quiver.Path.length p
  down := by
    intro j k p q h
    change 0 < (Quiver.Path.comp q p).length
    rw [Quiver.Path.length_comp]
    exact Nat.add_pos_right _ h

theorem no_reducibility (a : j ⟶ i) :
    ¬ Holds (eval reducible (ops K (pathSite Q))) := by
  rw [interpretation]
  apply not_em _ (positive i) (Quiver.Hom.toPath a)
  · exact Nat.lt_irrefl 0
  · exact Nat.zero_lt_one

#print axioms fieldModel
#print axioms interpretation
#print axioms no_reducibility
end
end ToposProof.Representations.Scalar
