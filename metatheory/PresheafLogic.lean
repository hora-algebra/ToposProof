import metatheory.Classifier
import metatheory.Readback

/-! Pointwise disjunction and a generic obstruction to Boolean logic. -/
namespace ToposProof.Presheaf
universe u
open Base Model
variable {C : Small.{u}} {A B : Presheaf C} {i j : C.Obj}

abbrev Predicate (A : Presheaf C) := Map A (truthValues C)
abbrev Forces (p : Predicate A) (x : A.obj i) := (p.app x).mem (C.id i)

def never (A : Presheaf C) : Predicate A :=
  ⟨fun _ => ⟨fun _ => False, fun _ _ h => h⟩, fun _ _ => rfl⟩

def union (p q : Predicate A) : Predicate A where
  app x := {
    mem f := (p.app x).mem f ∨ (q.app x).mem f
    down := fun f g h => h.imp ((p.app x).down f g) ((q.app x).down f g) }
  natural f x := by
    apply Sieve.ext
    intro _ g
    change ((p.app (A.res f x)).mem g ∨ (q.app (A.res f x)).mem g) ↔ _
    rw [p.natural, q.natural]
    exact Iff.rfl

abbrev TrueEverywhere (p : Predicate A) := Holds (E := category C) (X := A) p

theorem imply_pointwise (p q : Predicate A) :
    Holds (imply (E := category C) (X := A) p q) ↔
    ∀ i (x : A.obj i), Forces p x → Forces q x := by
  rw [hold_imply]
  constructor
  · intro h i x hx
    exact (element_holds q x).mp (h (element x) ((element_holds p x).mpr hx))
  · intro h X s hs
    apply (holds_iff _).mpr
    intro j x
    exact h j (s.app x) ((holds_iff _).mp hs j x)

theorem join_pointwise (p q : Predicate A) :
    Holds (join (E := category C) (X := A) p q) ↔
    ∀ i (x : A.obj i), Forces p x ∨ Forces q x := by
  constructor
  · intro h
    have hu : TrueEverywhere (union p q) :=
      join_elim h ((imply_pointwise p _).mpr fun _ _ hx => Or.inl hx)
        ((imply_pointwise q _).mpr fun _ _ hx => Or.inr hx)
    exact (holds_iff _).mp hu
  · intro h
    apply (holds_iff _).mpr
    intro i x
    apply (element_holds _ x).mp
    change Holds ((category C).comp (element x) (join _ _))
    rw [join_pull]
    rcases h i x with hx | hx
    · exact join_left ((element_holds p _).mpr hx) _
    · exact join_right _ ((element_holds q _).mpr hx)

theorem join_representable (p q : Predicate (rep i)) :
    Holds (join (E := category C) (X := rep i) p q) ↔
      TrueEverywhere p ∨ TrueEverywhere q := by
  have point (r : Predicate (rep i)) (h : Forces r (C.id i)) : TrueEverywhere r := by
    apply (holds_iff _).mpr
    intro j u
    change C.Hom j i at u
    have ht := (at_id r u (C.id i)).mpr (by rw [(maximal_iff _).mpr h]; exact True.intro)
    simpa only [rep, Small.comp_id] using ht
  constructor
  · exact fun h => ((join_pointwise p q).mp h i (C.id i)).imp (point p) (point q)
  · exact fun h => h.elim (fun hp => join_left hp _) (fun hq => join_right _ hq)

def em {g : Ctx} : Form g :=
  .bind (.all (a := .prop))
    (.bin .disj (.var .z) (.bin .imp (.var .z) (.lit .bot)))

/-- A single proper sieve with a member separates internal excluded middle
from validity in all presheaf models. -/
theorem not_em {M : Model (category C)} {g : Ctx}
    (ρ : M.Env g (category C).one) (P : Sieve i) (u : C.Hom j i)
    (proper : ¬ P.mem (C.id i)) (member : P.mem u) :
    ¬ Holds (eval em ρ) := by
  intro h
  have test := all_at.mp h ((category C).bang (rep i)) (element P)
  rcases (join_representable _ _).mp test with hp | hn
  · have e := (holds_iff _).mp hp i (C.id i)
    change P.mem (C.comp (C.id i) (C.id i)) at e
    exact proper (by simpa using e)
  · have h' := (hold_imply _ _).mp hn (Y := rep j) (element (A := rep i) u)
    have yes : TrueEverywhere (comp (element (A := rep i) u) (element P)) :=
      (element_holds (A := rep i) (i := j) (element P) u).mpr (by
        change P.mem (C.comp (C.id j) u)
        simpa using member)
    have no := h' yes
    change Holds ((category C).comp _ ((category C).bottom (rep i))) at no
    rw [bottom_pull] at no
    have hn' := bottom_elim no (never (rep j))
    exact (holds_iff _).mp hn' j (C.id j)

#print axioms not_em
end ToposProof.Presheaf
