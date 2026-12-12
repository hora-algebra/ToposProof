import GR.SheafExponent

/-!
# Intuitionistic logic with witnesses on covering cosieves

The closure operator is a nucleus. Its fixed predicates have the
usual Heyting implication, local disjunction and local existential
quantification. Pullback along a morphism preserves closure.
-/
noncomputable section
namespace GR.Synthetic.Formal
open Predicate
universe u v
variable {A B : Stage} {X : Space.{u}} {Y : Space.{v}} {p q r : Predicate X}

def sieve (p : Predicate X) {A : Stage} (x : X.obj A) : Truth A :=
  ((classified X) p).app x

theorem sieve_map (p : Predicate X) (x : X.obj A) (φ : Arrow A B) :
    sieve p (X.map φ x) = Truth.reindex φ (sieve p x) :=
  (((classified X) p).natural φ x).symm

def closure (p : Predicate X) : Predicate X where
  test x := Covers (sieve p x)
  stable φ x h := by rw [sieve_map]; exact h.pull φ

def Local (p : Predicate X) := (closure p).entails p

theorem from_here (p : Predicate X) : p.entails (closure p) :=
  fun x h _ φ => local_of_mem (p.stable φ x h)

theorem closure_mono (h : p.entails q) : (closure p).entails (closure q) :=
  fun _ c => Covers.mono c fun _ a => h _ a

theorem closure_local (p : Predicate X) : Local (closure p) := by
  intro A x c
  exact Covers.trans c fun φ a => by rw [← sieve_map]; exact a

theorem idempotent (p : Predicate X) : closure (closure p) = closure p :=
  Predicate.ext fun _ x => ⟨closure_local p x,from_here _ x⟩

theorem close_meet (p q : Predicate X) : closure (both p q) = both (closure p) (closure q) :=
  Predicate.ext fun _ _ =>
    ⟨fun h => ⟨Covers.mono h fun _ a => a.1,Covers.mono h fun _ a => a.2⟩,
      fun h => Covers.both h.1 h.2⟩

theorem close_pull (f : Morph X Y) (q : Predicate Y) :
    closure (Predicate.pull f q) = Predicate.pull f (closure q) := by
  apply Predicate.ext
  intro A x
  have e : sieve (Predicate.pull f q) x = sieve q (f.app x) := by
    apply Truth.ext
    intro B φ
    change q.test (f.app (X.map φ x)) ↔ q.test (Y.map φ (f.app x))
    rw [f.natural]
  change Covers (sieve (Predicate.pull f q) x) ↔ Covers (sieve q (f.app x))
  rw [e]

theorem Local.universal (hq : Local q) :
    (closure p).entails q ↔ p.entails q :=
  ⟨fun h {_} x a => h x (from_here p x a),fun h {_} x a => hq x (closure_mono h x a)⟩

theorem Local.meet (hp : Local p) (hq : Local q) : Local (both p q) := by
  unfold Local
  rw [close_meet]
  exact fun x a => ⟨hp x a.1,hq x a.2⟩

def disj (p q : Predicate X) := closure (either p q)
def bottom (X : Space.{u}) := closure (never X)
def negation (p : Predicate X) := implies p (bottom X)
def existsAlong (f : Morph X Y) (p : Predicate X) := closure (someAlong f p)

theorem disjunction (hr : Local r) :
    (disj p q).entails r ↔ p.entails r ∧ q.entails r := by
  rw [disj,hr.universal]
  exact ⟨fun h => ⟨fun x a => h x (.inl a),fun x a => h x (.inr a)⟩,
    fun h {_} x a => Or.elim a (h.1 x) (h.2 x)⟩

theorem existential (f : Morph X Y) (p : Predicate X) {q : Predicate Y} (hq : Local q) :
    (existsAlong f p).entails q ↔ p.entails (Predicate.pull f q) :=
  hq.universal.trans (Predicate.existential f p q)

theorem Local.substitute {q : Predicate Y} (hq : Local q) (f : Morph X Y) :
    Local (Predicate.pull f q) := by
  unfold Local
  rw [close_pull]
  exact fun x h => hq (f.app x) h

theorem Local.imp (hq : Local q) (p : Predicate X) : Local (implies p q) := by
  intro A x c B φ h
  apply hq
  rw [show (closure q).test (X.map φ x) = Covers (sieve q (X.map φ x)) from rfl,sieve_map]
  apply Covers.mono (Covers.pull c φ)
  intro C ψ a
  have z := p.stable ψ _ h
  rw [← X.composition] at z
  have e : (implies p q).test (X.map (ψ.comp φ) x) := a
  exact (implication (implies p q) p q).mpr (fun _ k => k) _ ⟨e,z⟩

theorem Local.forallAlong (hp : Local p) (f : Morph X Y) : Local (allAlong f p) := by
  intro A y c B φ x e
  apply hp
  apply Covers.mono (Covers.pull c φ)
  intro C ψ a
  have u : (allAlong f p).test (Y.map (ψ.comp φ) y) := a
  apply u C (Arrow.id C)
  rw [← f.natural,e,Y.identity,Y.composition]

theorem local_equality (h : IsSheaf Y) (f g : Morph X Y) :
    Local (X:=X) ⟨fun x => f.app x = g.app x,
      fun φ x e => by rw [← f.natural,← g.natural,e]⟩ := by
  intro A x c
  apply h.separated c
  intro B φ a
  rw [f.natural,g.natural]
  exact a

end GR.Synthetic.Formal
