import GR.LocalLogic

/-!
# The sheaf of closed truth values

Maps into this sheaf are precisely stable predicates admitting local
descent. Closure must hold after every extension of the context.
-/
noncomputable section
namespace GR.Synthetic.Formal
universe u
variable {A B C : Stage} {X : Space.{u}}

def Closed (S : Truth A) :=
  ∀ {B : Stage} (φ : Arrow A B), Covers (Truth.reindex φ S) → S.holds φ

abbrev Truths : Space where
  obj A := {S : Truth A // Closed S}
  map φ S := ⟨Truth.reindex φ S.val,fun ψ h => S.property (ψ.comp φ) h⟩
  identity _ := rfl
  composition _ _ _ := rfl

def omitProof : Morph Truths Omega := ⟨fun x => x.val,fun _ _ => rfl⟩

def classifyLocal (X : Space.{u}) : {p : Predicate X // Local p} ≃ Morph X Truths where
  toFun p := {
    app x := ⟨sieve p.val x,by
      intro B φ h
      rw [← sieve_map] at h
      exact p.property _ h⟩
    natural φ x := Subtype.ext (sieve_map p.val x φ).symm }
  invFun f := ⟨(Predicate.classified X).symm (omitProof.comp f),by
    intro A x h
    apply (f.app x).property (Arrow.id A)
    change Covers (sieve ((Predicate.classified X).symm (omitProof.comp f)) x) at h
    unfold sieve at h
    rw [Equiv.apply_symm_apply] at h
    exact h⟩
  left_inv p := Subtype.ext ((Predicate.classified X).symm_apply_apply p.val)
  right_inv f := Morph.ext fun A x => Subtype.ext (congrArg
    (fun t : Morph X Omega => t.app x) ((Predicate.classified X).apply_symm_apply (omitProof.comp f)))

namespace FamilyOn
variable {S : Truth A} (m : FamilyOn Truths S)

def assemble : Truth A where
  holds {B} φ := ∀ (C : Stage) (ψ : Arrow B C) (a : S.holds (ψ.comp φ)),
    (m.val (ψ.comp φ) a).val.holds (Arrow.id C)
  stable _ ψ h _ η := h _ (η.comp ψ)

theorem assemble_eq (φ : Arrow A B) (a : S.holds φ) :
    Truth.reindex φ m.assemble = (m.val φ a).val := by
  apply Truth.ext
  intro C ψ
  have e {E : Stage} (η : Arrow B E) :
      (m.val (η.comp φ) (S.stable _ _ a)).val.holds (Arrow.id E) ↔ (m.val φ a).val.holds η :=
    Iff.of_eq (congrArg (fun t : Truths.obj E => t.val.holds (Arrow.id E)) (m.natural φ a η).symm)
  exact ⟨fun h => (e ψ).mp (h C (Arrow.id C) (S.stable φ ψ a)),
    fun h _ η _ => (e (η.comp ψ)).mpr ((m.val φ a).val.stable ψ η h)⟩

theorem assemble_closed : Closed m.assemble := by
  intro B φ h C ψ a
  have k : Covers (Truth.reindex (ψ.comp φ) m.assemble) := h.pull ψ
  rw [m.assemble_eq _ a] at k
  exact (m.val _ a).property (Arrow.id C) k

end FamilyOn

theorem truths_sheaf : IsSheaf Truths := by
  intro A S c m
  refine ⟨⟨m.assemble,m.assemble_closed⟩,fun φ a => Subtype.ext (m.assemble_eq _ a),?_⟩
  intro t ht
  apply Subtype.ext
  apply Truth.ext
  intro B φ
  have e (C : Stage) (ψ : Arrow B C) (a : S.holds (ψ.comp φ)) :
      t.val.holds (ψ.comp φ) ↔ (m.val (ψ.comp φ) a).val.holds (Arrow.id C) :=
    Iff.of_eq (congrArg (fun u : Truths.obj C => u.val.holds (Arrow.id C)) (ht (ψ.comp φ) a))
  exact ⟨fun h C ψ a => (e C ψ a).mp (t.val.stable _ _ h),fun h =>
    t.property φ ((c.pull φ).mono fun ψ a => (e _ ψ a).mpr (h _ ψ a))⟩

end GR.Synthetic.Formal
