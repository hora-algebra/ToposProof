import metatheory.Splitting

/-! From the two replayed packets to a product decomposition by arrows. -/
namespace ToposProof.Splitting.Projection
open Base
universe u v
variable {E : Base.{u,v}} {V X : E.Obj} {a : Arithmetic E V} (f : Projection a)

abbrev ker := E.equalizer f.e (E.bang V ≫ₜ a.z)
abbrev fixed := E.equalizer f.e (E.ident V)

def kerIn : E.Hom f.ker V := E.incl _ _
def imIn : E.Hom f.fixed V := E.incl _ _

theorem ker_iff (x : E.Hom X V) :
    (∃ y : E.Hom X f.ker, y ≫ₜ f.kerIn = x) ↔ x ≫ₜ f.e = E.bang X ≫ₜ a.z := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [kerIn, assoc, E.condition, ← assoc, ← assoc, comp_bang]
  · intro h
    exact E.factor _ _ x (by rw [← assoc, comp_bang, h])

theorem fixed_iff (x : E.Hom X V) :
    (∃ y : E.Hom X f.fixed, y ≫ₜ f.imIn = x) ↔ x ≫ₜ f.e = x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [imIn, assoc, E.condition, comp_id]
  · intro h
    exact E.factor _ _ x (by rw [comp_id, h])

variable [Topos E]

theorem image_iff (x : E.Hom X V) :
    (∃ y : E.Hom X f.fixed, y ≫ₜ f.imIn = x) ↔
      ∃ (U : E.Obj) (s : E.Hom U X) (_ : Epi s) (w : E.Hom U V),
        w ≫ₜ f.e = s ≫ₜ x :=
  (f.fixed_iff x).trans (Idempotent.arrow_image (line E V) f.e f.idem x).symm

abbrev summands := E.prod f.ker f.fixed

def left : E.Hom f.summands V := E.fst _ _ ≫ₜ f.kerIn
def right : E.Hom f.summands V := E.snd _ _ ≫ₜ f.imIn
def sum : E.Hom f.summands V := E.pair f.left f.right ≫ₜ a.add

/-- Projection along the two factors, with specified components. -/
theorem decomposition :
    ∃ split : E.Hom V f.summands,
      split ≫ₜ f.left = E.pair (E.ident V) f.e ≫ₜ a.sub ∧
      split ≫ₜ f.right = f.e ∧
      split ≫ₜ f.sum = E.ident V ∧ f.sum ≫ₜ split = E.ident f.summands := by
  obtain ⟨h, recover⟩ := inverse a f
  have parts := h (E.ident V)
  simp only [id_comp] at parts
  obtain ⟨k, hk⟩ := (f.ker_iff _).mpr parts.1.1
  obtain ⟨w, hw⟩ := (f.fixed_iff _).mpr parts.1.2
  have l : E.pair k w ≫ₜ f.left = E.pair (E.ident V) f.e ≫ₜ a.sub := by
    rw [left, ← assoc, pair_fst, hk]
  have r : E.pair k w ≫ₜ f.right = f.e := by
    rw [right, ← assoc, pair_snd, hw]
  refine ⟨E.pair k w, l, r, ?_, ?_⟩
  · rw [sum, ← assoc, comp_pair, l, r, parts.2]
  · have rev := recover f.left f.right
      ((f.ker_iff _).mp ⟨E.fst _ _, rfl⟩) ((f.fixed_iff _).mp ⟨E.snd _ _, rfl⟩)
    apply prod_ext
    · apply E.incl_mono f.e (E.bang V ≫ₜ a.z)
      change ((f.sum ≫ₜ E.pair k w) ≫ₜ E.fst _ _) ≫ₜ f.kerIn = _
      rw [id_comp, assoc, assoc, show E.pair k w ≫ₜ (E.fst _ _ ≫ₜ f.kerIn) = _ from l,
        ← assoc, comp_pair, comp_id]
      exact rev.1
    · apply E.incl_mono f.e (E.ident V)
      change ((f.sum ≫ₜ E.pair k w) ≫ₜ E.snd _ _) ≫ₜ f.imIn = _
      rw [id_comp, assoc, assoc, show E.pair k w ≫ₜ (E.snd _ _ ≫ₜ f.imIn) = _ from r]
      exact rev.2

#print axioms image_iff
#print axioms decomposition
end ToposProof.Splitting.Projection
