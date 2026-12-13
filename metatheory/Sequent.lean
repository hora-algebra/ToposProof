import metatheory.Soundness

/-! A sequent is valid precisely when the classified subobject of its
hypotheses factors through the classified subobject of its conclusion. -/
namespace ToposProof
open Base
universe u v
variable {E : Base.{u,v}} [Topos E] {M : Model E} {g : Ctx}
  {H : Hyps g} {p : Form g} {X Y : E.Obj}

def Base.Included (p q : E.Pred X) : Prop :=
  ∃ k : E.Hom (support p) (support q), k ≫ₜ subobject q = subobject p

omit [Topos E] in
theorem Base.included_iff (p q : E.Pred X) :
    Included p q ↔ ∀ {U} (s : E.Hom U X), Holds (s ≫ₜ p) → Holds (s ≫ₜ q) := by
  constructor
  · rintro ⟨k, hk⟩ U s hs
    obtain ⟨t, rfl⟩ := (sub_spec p _).mp hs
    exact (sub_spec q _).mpr ⟨t ≫ₜ k, by rw [assoc, hk]⟩
  · intro h
    apply (sub_spec q _).mp
    apply h
    exact (sub_spec p _).mpr ⟨E.ident _, E.id_comp _⟩

namespace Model

def premises (M : Model E) : Hyps g → E.Pred (M.context g)
  | [] => E.trueAt _
  | q :: qs => meet (M.denote q) (M.premises qs)

theorem premises_at (M : Model E) (H : Hyps g) (s : E.Hom Y (M.context g)) :
    Holds (s ≫ₜ M.premises H) ↔ Satisfies ((M.taut g).pull s) H := by
  induction H with
  | nil =>
    rw [premises, comp_true]
    exact ⟨fun _ p h => (nomatch h), fun _ => rfl⟩
  | cons p ps ih =>
    rw [premises, meet_pull, hold_meet, denote, reindex, ih]
    exact ⟨fun h => h.2.cons h.1,
      fun h => ⟨h _ (.head _), fun q hq => h q (.tail _ hq)⟩⟩

theorem sequent_iff (M : Model E) (H : Hyps g) (p : Form g) :
    M.Entails H p ↔ Included (M.premises H) (M.denote p) := by
  rw [included_iff]
  constructor
  · intro h U s hs
    rw [denote, reindex]
    exact h _ ((premises_at M H s).mp hs)
  · intro h U ρ hρ
    rw [← eval_denote]
    apply h
    rwa [premises_at, Env.taut_tuple]

/-- Operations are variables of the signature context. A model of a list
of closed axioms interprets each operation by a global element at its type. -/
structure TheoryModel (M : Model E) (axioms : Hyps g) where
  ops : M.Env g E.one
  laws : Satisfies ops axioms

end Model

theorem Deriv.inclusion (D : Deriv H p) (M : Model E) :
    Included (M.premises H) (M.denote p) :=
  (M.sequent_iff H p).mp (D.sound M)

theorem Deriv.in_model (D : Deriv H p) (F : M.TheoryModel H) :
    Holds (Model.eval p F.ops) := D.sound M F.ops F.laws

#print axioms Deriv.inclusion
#print axioms Deriv.in_model
end ToposProof
