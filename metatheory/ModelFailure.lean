import metatheory.Readback
import metatheory.LocalWitness

namespace ToposProof.Actions
open Base Model Idempotent

/-- A well-typed interpretation of the operation which cannot be extended
to an interpretation of the theory. -/
abbrev bits : Model (category integers) := ⟨fun _ => trivial integers Bool⟩

def toggle : Map (trivial integers Bool) (trivial integers Bool) :=
  ⟨Bool.not, fun _ _ => rfl⟩

def off : Map (trivial integers Unit) (trivial integers Bool) :=
  ⟨fun _ => false, fun _ _ => rfl⟩

theorem no_toggle_model :
    ¬ ∃ F : Data bits, F.ops = operation bits toggle := by
  rintro ⟨F, he⟩
  have h := F.laws
  rw [he] at h
  have idem := h _ (.head _)
  have at_off := all_at.mp idem ((category integers).ident (category integers).one) off
  have bad := (hold_equal _ _).mp at_off
  have pt := congrArg (fun f : Map (trivial integers Unit) (trivial integers Bool) => f.run ()) bad
  change false = true at pt
  cases pt

#print axioms no_toggle_model
end ToposProof.Actions
