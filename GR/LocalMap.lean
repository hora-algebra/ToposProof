import GR.SheafTruth

/-!
# Maps that become isomorphisms locally

A map is locally surjective if a section of the target admits lifts
on a cover. It reflects equality locally if two sections identified by
the map agree on a cover. The latter allows nonseparated sources.
-/
noncomputable section
namespace GR.Synthetic.Formal
universe u v w
variable {A B C : Stage} {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}

def equalOn (X : Space.{u}) {A : Stage} (x y : X.obj A) : Truth A where
  holds φ := X.map φ x = X.map φ y
  stable φ ψ h := by rw [X.composition,X.composition,h]

def EqualLocally (X : Space.{u}) {A : Stage} (x y : X.obj A) := Covers (equalOn X x y)

namespace EqualLocally
variable {x y z : X.obj A}

theorem of_eq (h : x = y) : EqualLocally X x y :=
  fun _ φ => local_of_mem (congrArg (X.map φ) h)

theorem symm (h : EqualLocally X x y) : EqualLocally X y x :=
  Covers.mono h fun _ a => Eq.symm a

theorem trans (h : EqualLocally X x y) (k : EqualLocally X y z) : EqualLocally X x z :=
  (Covers.both h k).mono fun _ a => Eq.trans a.1 a.2

theorem change (h : EqualLocally X x y) (φ : Arrow A B) :
    EqualLocally X (X.map φ x) (X.map φ y) :=
  (Covers.pull h φ).mono fun ψ a => (X.composition φ ψ x).symm.trans
    (Eq.trans a (X.composition φ ψ y))

theorem descend {S : Truth A} (c : Covers S)
    (e : ∀ {B} (φ : Arrow A B), S.holds φ → EqualLocally X (X.map φ x) (X.map φ y)) :
    EqualLocally X x y :=
  c.trans fun φ h => Covers.mono (e φ h) fun ψ a =>
    (X.composition φ ψ x).trans (Eq.trans a (X.composition φ ψ y).symm)

theorem push (f : Morph X Y) (h : EqualLocally X x y) : EqualLocally Y (f.app x) (f.app y) :=
  Covers.mono h fun φ a => (f.natural φ x).trans
    ((congrArg f.app a).trans (f.natural φ y).symm)

theorem into (f : Morph X Y) (s : IsSheaf Y) (h : EqualLocally X x y) : f.app x = f.app y :=
  s.separated (h.push f) fun _ e => e

end EqualLocally

def liftable (f : Morph X Y) {A : Stage} (y : Y.obj A) : Truth A where
  holds {B} φ := ∃ x : X.obj B, f.app x = Y.map φ y
  stable φ ψ h := by
    obtain ⟨x,hx⟩ := h
    exact ⟨X.map ψ x,by rw [← f.natural,hx,Y.composition]⟩

structure LocalIso (f : Morph X Y) : Prop where
  onto {A : Stage} (y : Y.obj A) : Covers (liftable f y)
  reflect {A : Stage} {x y : X.obj A} : f.app x = f.app y → EqualLocally X x y

theorem LocalIso.id (X : Space.{u}) : LocalIso (Morph.id X) :=
  ⟨fun y _ φ => local_of_mem ⟨X.map φ y,rfl⟩,fun e => EqualLocally.of_eq e⟩

theorem LocalIso.pull_eq {f : Morph X Y} (h : LocalIso f) {x y : X.obj A}
    (e : EqualLocally Y (f.app x) (f.app y)) : EqualLocally X x y :=
  EqualLocally.descend e fun φ a => h.reflect
    ((f.natural φ x).symm.trans (Eq.trans a (f.natural φ y)))

theorem LocalIso.comp {f : Morph X Y} {g : Morph Y Z} (b : LocalIso g) (a : LocalIso f) :
    LocalIso (g.comp f) := by
  refine ⟨?_,fun e => a.pull_eq (b.reflect e)⟩
  intro A z
  apply (b.onto z).trans
  rintro B φ ⟨y,hy⟩
  apply (a.onto y).mono
  rintro C ψ ⟨x,hx⟩
  exact ⟨x,(congrArg g.app hx).trans ((g.natural ψ y).symm.trans
    ((congrArg (Z.map ψ) hy).trans (Z.composition _ _ _).symm))⟩

end GR.Synthetic.Formal
