import GR.SmoothDual

/-!
# Contexts, products and internal function spaces

This is a direct functor-of-points presentation of presheaf semantics
on the opposite of the smooth-algebra category. A function available in
context A acts also in every extension of A and commutes with substitution.
We allow a universe increase for large function spaces.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth

universe u v w

structure Space where
  obj : Stage → Type u
  map {A B : Stage} : Arrow A B → obj A → obj B
  identity {A : Stage} (x : obj A) : map (Arrow.id A) x = x
  composition {A B C : Stage} (f : Arrow A B) (g : Arrow B C) (x : obj A) :
    map (g.comp f) x = map g (map f x)

structure Morph (X : Space.{u}) (Y : Space.{v}) where
  app {A : Stage} : X.obj A → Y.obj A
  natural {A B : Stage} (φ : Arrow A B) (x : X.obj A) : Y.map φ (app x) = app (X.map φ x)

variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}
variable {A B C : Stage}

namespace Morph

@[ext] theorem ext {f g : Morph X Y} (h : ∀ A (x : X.obj A), f.app x = g.app x) :
    f = g := by
  cases f
  cases g
  congr
  funext A x
  exact h A x

def id (X : Space.{u}) : Morph X X where
  app x := x
  natural _ _ := rfl

def comp (g : Morph Y Z) (f : Morph X Y) : Morph X Z where
  app x := g.app (f.app x)
  natural φ x := by rw [g.natural, f.natural]

end Morph

abbrev product (X : Space.{u}) (Y : Space.{v}) : Space where
  obj A := X.obj A × Y.obj A
  map φ p := (X.map φ p.1, Y.map φ p.2)
  identity _ := Prod.ext (X.identity _) (Y.identity _)
  composition f g _ := Prod.ext (X.composition f g _) (Y.composition f g _)

abbrev representable (A : Stage) : Space where
  obj B := Arrow A B
  map φ f := φ.comp f
  identity _ := rfl
  composition _ _ _ := rfl

def yoneda (A : Stage) (X : Space.{u}) : Morph (representable A) X ≃ X.obj A where
  toFun f := f.app (Arrow.id A)
  invFun x := {
    app φ := X.map φ x
    natural ψ φ := (X.composition φ ψ x).symm }
  left_inv f := Morph.ext fun _ φ => f.natural φ (Arrow.id A)
  right_inv x := X.identity x

/-- A generalized element of the function object at A. -/
structure Family (X : Space.{u}) (Y : Space.{v}) (A : Stage) where
  app {B : Stage} (φ : Arrow A B) : X.obj B → Y.obj B
  natural {B C : Stage} (φ : Arrow A B) (ψ : Arrow B C) (x : X.obj B) :
    Y.map ψ (app φ x) = app (ψ.comp φ) (X.map ψ x)

@[ext] theorem Family.ext {f g : Family X Y A}
    (h : ∀ B (φ : Arrow A B) (x : X.obj B), f.app φ x = g.app φ x) : f = g := by
  cases f
  cases g
  congr
  funext B φ x
  exact h B φ x

def Family.reindex (φ : Arrow A B) (f : Family X Y A) : Family X Y B where
  app ψ := f.app (ψ.comp φ)
  natural ψ η x := f.natural (ψ.comp φ) η x

abbrev exponential (X : Space.{u}) (Y : Space.{v}) : Space where
  obj := Family X Y
  map := Family.reindex
  identity _ := rfl
  composition _ _ _ := rfl

def application (X : Space.{u}) (Y : Space.{v}) :
    Morph (product (exponential X Y) X) Y where
  app {A} p := p.1.app (Arrow.id A) p.2
  natural {A _} φ p := p.1.natural (Arrow.id A) φ p.2

/-- The exponential universal property, including parameters. -/
def curry (Z : Space.{w}) (X : Space.{u}) (Y : Space.{v}) :
    Morph (product Z X) Y ≃ Morph Z (exponential X Y) where
  toFun f := {
    app z := {
      app φ x := f.app (Z.map φ z, x)
      natural φ ψ x := by
        rw [Z.composition]
        exact f.natural ψ (Z.map φ z, x) }
    natural φ z := Family.ext fun B ψ x =>
      congrArg (fun y => f.app (y,x)) (Z.composition φ ψ z) }
  invFun g := {
    app {A} p := (g.app p.1).app (Arrow.id A) p.2
    natural {A B} φ p := by
      change _ = (g.app (Z.map φ p.1)).app (Arrow.id B) (X.map φ p.2)
      rw [← g.natural]
      exact (g.app p.1).natural (Arrow.id A) φ p.2 }
  left_inv f := Morph.ext fun A p =>
    congrArg (fun z => f.app (z, p.2)) (Z.identity p.1)
  right_inv g := Morph.ext fun A z => Family.ext fun B φ x =>
    congrArg (fun h : Family X Y B => h.app (Arrow.id B) x) (g.natural φ z).symm

/-- Smooth scalars and the subobject of square-zero scalars. -/
abbrev Line : Space where
  obj A := A.ring
  map φ x := φ.hom x
  identity _ := rfl
  composition _ _ _ := rfl

abbrev D : Space where
  obj := Inf
  map := Inf.map
  identity _ := rfl
  composition _ _ _ := rfl

abbrev Pt {I : Type} [Fintype I] (U : Domain I) (A : Stage) :=
  {x : I → A.ring // A.In U x}

abbrev openSpace {I : Type} [Fintype I] (U : Domain I) : Space where
  obj := Pt U
  map φ x := ⟨_, x.property.map φ.faces⟩
  identity _ := rfl
  composition _ _ _ := rfl

end GR.Synthetic
