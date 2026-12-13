import gravity.Classifier

/-! Kripke–Joyal clauses for the connectives defined by the ToposProof
interpreter. A point here is a section at any smooth stage. -/
namespace ToposProof.Gravity
open GR.Synthetic GR.Synthetic.Formal Base
noncomputable section
variable {X Y : Sheaf} {A : Stage}

def meaning (p : E.Pred X) : Predicate X.space := ((classifyLocal X.space).symm p).val

abbrev Forces (p : E.Pred X) (x : X.space.obj A) : Prop := (meaning p).test x

theorem closed (p : E.Pred X) : Local (meaning p) :=
  ((classifyLocal X.space).symm p).property

def encode (q : Predicate X.space) (h : Local q) : E.Pred X :=
  classifyLocal X.space ⟨q,h⟩

theorem meaning_encode (q : Predicate X.space) (h : Local q) :
    meaning (encode (X := X) q h) = q :=
  congrArg Subtype.val ((classifyLocal X.space).symm_apply_apply ⟨q,h⟩)

theorem forces_top (p : E.Pred X) (x : X.space.obj A) :
    Forces p x ↔ p.app x = top A := by
  constructor
  · intro h
    exact Subtype.ext (Truth.ext fun _ u => ⟨fun _ => True.intro,
      fun _ => (p.app x).val.stable (Arrow.id A) u h⟩)
  · intro h
    change (p.app x).val.holds _
    rw [h]
    exact True.intro

theorem forces_equal (f g : Hom X Y) (x : X.space.obj A) :
    Forces (equal (E := E) (X := X) (A := Y) f g) x ↔ f.app x = g.app x := by
  change (∃ y : (eqSpace f g).obj A, y.val = X.space.map (Arrow.id A) x) ↔ _
  rw [X.space.identity]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun h => ⟨⟨x,h⟩, rfl⟩⟩

theorem forces_meet (p q : E.Pred X) (x : X.space.obj A) :
    Forces (meet p q) x ↔ Forces p x ∧ Forces q x := by
  rw [meet, forces_equal, forces_top p, forces_top q]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

theorem forces_imply (p q : E.Pred X) (x : X.space.obj A) :
    Forces (imply p q) x ↔ ∀ B (u : Arrow A B),
      Forces p (X.space.map u x) → Forces q (X.space.map u x) := by
  rw [imply, forces_equal]
  constructor
  · intro e B u a
    have hx := (at_stage p x u).mpr a
    rw [← e] at hx
    exact ((forces_meet _ _ _).mp ((at_stage _ x u).mp hx)).2
  · intro h
    apply Subtype.ext
    apply Truth.ext
    intro B u
    rw [at_stage (meet p q) x u, at_stage p x u]
    exact (forces_meet p q _).trans ⟨And.left, fun a => ⟨a,h B u a⟩⟩

theorem forces_every (p : E.Pred (pairSheaf X Y)) (x : X.space.obj A) :
    Forces (every (X := X) (A := Y) p) x ↔
      ∀ B (u : Arrow A B) (y : Y.space.obj B), Forces p (X.space.map u x,y) := by
  rw [every, forces_equal]
  constructor
  · intro h B u y
    exact (forces_top _ _).mpr (congrArg (fun f : Family Y.space Truths A => f.app u y) h)
  · intro h
    exact Family.ext fun B u y => (forces_top _ _).mp (h B u y)

theorem entails_iff (p q : E.Pred X) :
    (meaning p).entails (meaning q) ↔ Holds (imply p q) := by
  rw [holds_iff]
  constructor
  · intro h A x
    exact (forces_imply p q x).mpr (fun _ _ => h _)
  · intro h A x
    have e := (forces_imply p q x).mp (h A x) A (Arrow.id A)
    rwa [X.space.identity] at e

#print axioms forces_every
#print axioms entails_iff
end
end ToposProof.Gravity
