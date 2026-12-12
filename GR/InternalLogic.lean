import GR.InternalTangent

/-!
# Intuitionistic semantics at smooth stages

Predicates are stable under extension. Their truth values are cosieves
on the algebra category. Implication and universal quantification test
all further extensions, while existential witnesses are local to the
current stage (presheaf semantics). Lean's external logic is classical.
-/

noncomputable section
namespace GR.Synthetic

universe u v
variable {A B C : Stage} {X : Space.{u}} {Y : Space.{v}}

structure Truth (A : Stage) where
  holds {B : Stage} : Arrow A B → Prop
  stable {B C : Stage} (φ : Arrow A B) (ψ : Arrow B C) :
    holds φ → holds (ψ.comp φ)

@[ext] theorem Truth.ext {p q : Truth A} (e : ∀ B (φ : Arrow A B), p.holds φ ↔ q.holds φ) :
    p = q := by
  cases p
  cases q
  congr
  funext B φ
  exact propext (e B φ)

def Truth.reindex (φ : Arrow A B) (p : Truth A) : Truth B where
  holds ψ := p.holds (ψ.comp φ)
  stable ψ η := p.stable (ψ.comp φ) η

abbrev Omega : Space where
  obj := Truth
  map := Truth.reindex
  identity _ := rfl
  composition _ _ _ := rfl

structure Predicate (X : Space.{u}) where
  test {A : Stage} : X.obj A → Prop
  stable {A B : Stage} (φ : Arrow A B) (x : X.obj A) : test x → test (X.map φ x)

namespace Predicate

@[ext] theorem ext {p q : Predicate X}
    (e : ∀ A (x : X.obj A), p.test x ↔ q.test x) : p = q := by
  cases p
  cases q
  congr
  funext A x
  exact propext (e A x)

def classified (X : Space.{u}) : Predicate X ≃ Morph X Omega where
  toFun p := {
    app x := {
      holds φ := p.test (X.map φ x)
      stable φ ψ hx := by rw [X.composition]; exact p.stable _ _ hx }
    natural φ x := Truth.ext fun B ψ => by
      change p.test (X.map (ψ.comp φ) x) ↔ p.test (X.map ψ (X.map φ x))
      rw [X.composition] }
  invFun f := {
    test {A} x := (f.app x).holds (Arrow.id A)
    stable {A B} φ x hx := by
      rw [← f.natural]
      exact (f.app x).stable (Arrow.id A) φ hx }
  left_inv p := ext fun A x => by
    change p.test (X.map (Arrow.id A) x) ↔ p.test x
    rw [X.identity]
  right_inv f := Morph.ext fun _ x => Truth.ext fun B φ => by
    change (f.app (X.map φ x)).holds (Arrow.id B) ↔ (f.app x).holds φ
    rw [← f.natural]
    rfl

def entails (p q : Predicate X) : Prop := ∀ {A} (x : X.obj A), p.test x → q.test x

def both (p q : Predicate X) : Predicate X where
  test x := p.test x ∧ q.test x
  stable φ x h := ⟨p.stable φ x h.1, q.stable φ x h.2⟩

def either (p q : Predicate X) : Predicate X where
  test x := p.test x ∨ q.test x
  stable φ x := Or.imp (p.stable φ x) (q.stable φ x)

def never (X : Space.{u}) : Predicate X where
  test _ := False
  stable _ _ := False.elim

def implies (p q : Predicate X) : Predicate X where
  test {A} x := ∀ B (φ : Arrow A B), p.test (X.map φ x) → q.test (X.map φ x)
  stable φ x h C ψ := by
    have e := h C (ψ.comp φ)
    rw [X.composition] at e
    exact e

def neg (p : Predicate X) : Predicate X := implies p (never X)

theorem implication (p q r : Predicate X) :
    (both p q).entails r ↔ p.entails (implies q r) := by
  constructor
  · intro h A x hx _ φ hy
    exact h _ ⟨p.stable φ x hx, hy⟩
  · intro h A x hx
    have e := h x hx.1 A (Arrow.id A)
    rw [X.identity] at e
    exact e hx.2

def pull (f : Morph X Y) (q : Predicate Y) : Predicate X where
  test x := q.test (f.app x)
  stable φ x hx := by rw [← f.natural]; exact q.stable _ _ hx

def someAlong (f : Morph X Y) (p : Predicate X) : Predicate Y where
  test {A} y := ∃ x : X.obj A, f.app x = y ∧ p.test x
  stable φ _ h := by
    obtain ⟨x,rfl,hx⟩ := h
    exact ⟨X.map φ x, (f.natural φ x).symm, p.stable φ x hx⟩

def allAlong (f : Morph X Y) (p : Predicate X) : Predicate Y where
  test {A} y := ∀ B (φ : Arrow A B) (x : X.obj B), f.app x = Y.map φ y → p.test x
  stable φ _ h C ψ x hx := h C (ψ.comp φ) x (by rw [Y.composition]; exact hx)

theorem existential (f : Morph X Y) (p : Predicate X) (q : Predicate Y) :
    (someAlong f p).entails q ↔ p.entails (pull f q) := by
  constructor
  · intro h A x hx
    exact h (f.app x) ⟨x,rfl,hx⟩
  · rintro h A _ ⟨x,rfl,hx⟩
    exact h x hx

theorem universal (f : Morph X Y) (p : Predicate X) (q : Predicate Y) :
    (pull f q).entails p ↔ q.entails (allAlong f p) := by
  constructor
  · intro h A y hy B φ x hx
    apply h x
    change q.test (f.app x)
    rw [hx]
    exact q.stable φ y hy
  · intro h A x hx
    exact h (f.app x) hx A (Arrow.id A) x (Y.identity _).symm

end Predicate

def vanishes : Predicate D where
  test t := t.val = 0
  stable φ t h := by
    change φ.hom t.val = 0
    rw [h, map_zero]

/-- The generic nilpotent does not satisfy the internal disjunction
“zero or not zero”. Reduction is a future stage in this semantics. -/
theorem undecided (A : Stage) [Nontrivial A.ring] :
    ¬ (vanishes.either vanishes.neg).test (genericInf A) := by
  rintro (h|h)
  · exact one_ne_zero (α:=A.ring) (congrArg TrivSqZeroExt.snd h)
  · exact h A (reduceBase A) rfl

theorem excluded_middle_fails :
    ¬ ∀ A (t : D.obj A), (vanishes.either vanishes.neg).test t := by
  let U : Smooth.Domain Unit := ⟨Set.univ, isOpen_univ⟩
  let x : Smooth.Point U := ⟨fun _ => 0, Set.mem_univ _⟩
  let : Nontrivial (chartStage U).ring :=
    ⟨⟨0,1,fun h => zero_ne_one (α:=ℝ) (congrArg (Smooth.eval x) h)⟩⟩
  exact fun h => undecided (chartStage U) (h _ _)

end GR.Synthetic
