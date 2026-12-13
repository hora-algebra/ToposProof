import metatheory.Logic

/-!
Existence is the least upper bound of a family of truth values. We prove
that it holds exactly when a witness exists after an epimorphic base change.
-/

namespace ToposProof.Base
universe u v
variable {E : Base.{u,v}} [Topos E] {X Y Z A B : E.Obj}

def existsP (p : E.Pred (E.prod X A)) : E.Pred X :=
  let x := E.fst X E.Ω
  let r := E.snd X E.Ω
  every (imply (every (imply (lift x A ≫ₜ p) (E.fst _ A ≫ₜ r))) r)

omit [Topos E] in
theorem lift_comp (s : E.Hom Y X) (t : E.Hom Z Y) (A : E.Obj) :
    lift t A ≫ₜ lift s A = lift (t ≫ₜ s) A := by
  unfold lift
  rw [comp_pair, ← assoc, pair_fst, pair_snd, assoc]

theorem exists_pull (p : E.Pred (E.prod X A)) (s : E.Hom Y X) :
    s ≫ₜ existsP p = existsP (lift s A ≫ₜ p) := by
  simp only [existsP, every_pull, imply_pull, ← assoc, lift, comp_pair,
    pair_fst, pair_snd]

theorem exists_intro {p : E.Pred (E.prod X A)} (a : E.Hom X A)
    (h : Holds (E.pair (E.ident X) a ≫ₜ p)) : Holds (existsP p) := by
  apply (hold_every _).mpr
  apply (hold_imply _ _).mpr
  intro Y s ha
  rw [every_at] at ha
  specialize ha (E.ident Y) (s ≫ₜ E.fst X E.Ω ≫ₜ a)
  simp only [id_comp, imply_pull, ← assoc, pair_lift, pair_fst] at ha
  apply imply_mp ha
  have e := pull h (s ≫ₜ E.fst X E.Ω)
  simpa only [← assoc, comp_pair, comp_id] using e

theorem exists_elim {p : E.Pred (E.prod X A)} {q : E.Pred X}
    (h : Holds (existsP p)) (step : Holds (imply p (E.fst X A ≫ₜ q))) : Holds q := by
  unfold existsP at h
  have e := every_elim h q
  simp only [imply_pull, every_pull, ← assoc, lift, comp_pair, pair_fst, pair_snd,
    comp_id, pair_proj, id_comp] at e
  exact imply_mp e ((hold_every _).mpr step)

/-- Local witnesses may vary along the cover. -/
def Locally (p : E.Pred (E.prod X A)) : Prop :=
  ∃ (U : E.Obj) (e : E.Hom U X) (_ : Epi e) (a : E.Hom U A), Holds (E.pair e a ≫ₜ p)

/-- The projection from the classified subobject is a cover. -/
theorem exists_epi {p : E.Pred (E.prod X A)} (h : Holds (existsP p)) :
    Epi (subobject p ≫ₜ E.fst X A) := by
  intro B f g hfg
  apply (hold_equal _ _).mp
  apply exists_elim h
  apply (hold_imply _ _).mpr
  intro U x hx
  obtain ⟨k, rfl⟩ := (sub_spec p x).mp hx
  rw [← assoc, equal_at, assoc, assoc, assoc]
  simp only [assoc] at hfg
  rw [hfg, assoc]

theorem exists_local {p : E.Pred (E.prod X A)} (h : Holds (existsP p)) : Locally p := by
  refine ⟨support p, _, exists_epi h, subobject p ≫ₜ E.snd X A, ?_⟩
  rw [pair_eta, sub_spec p]
  exact ⟨E.ident _, E.id_comp _⟩

theorem hold_exists (p : E.Pred (E.prod X A)) : Holds (existsP p) ↔ Locally p := by
  refine ⟨exists_local, ?_⟩
  rintro ⟨U, e, he, a, h⟩
  apply he
  rw [comp_true, exists_pull]
  apply exists_intro a
  rwa [← assoc, pair_lift, id_comp]

/-- A subobject and its direct image along projection, characterized by
the adjunction, without assuming the existence of an image factorization. -/
theorem exists_adj (p : E.Pred (E.prod X A)) (q : E.Pred X) :
    Holds (imply (existsP p) q) ↔ Holds (imply p (E.fst X A ≫ₜ q)) := by
  rw [hold_imply, hold_imply]
  constructor
  · intro h U t ht
    rw [← assoc]
    apply h
    rw [exists_pull]
    apply exists_intro (t ≫ₜ E.snd X A)
    rwa [← assoc, pair_lift, id_comp, pair_eta]
  · intro h U t ht
    rw [exists_pull, hold_exists] at ht
    obtain ⟨V, e, he, a, ha⟩ := ht
    apply he
    rw [comp_true]
    rw [← assoc, pair_lift] at ha
    have hq := h _ ha
    rwa [← assoc, pair_fst, assoc] at hq

theorem every_adj (p : E.Pred (E.prod X A)) (q : E.Pred X) :
    Holds (imply q (every p)) ↔ Holds (imply (E.fst X A ≫ₜ q) p) := by
  rw [hold_imply, hold_imply]
  constructor
  · intro h U t ht
    rw [← assoc] at ht
    have hp := h _ ht
    rw [every_at] at hp
    simpa only [id_comp, pair_eta] using hp (E.ident U) (t ≫ₜ E.snd X A)
  · intro h U t ht
    rw [every_at]
    intro V u a
    apply h
    rw [← assoc, pair_fst, assoc]
    exact pull ht _

#print axioms hold_exists
#print axioms exists_adj
#print axioms every_adj
end ToposProof.Base
