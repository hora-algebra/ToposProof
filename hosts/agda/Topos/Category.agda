{-# OPTIONS --safe --without-K #-}
module Topos.Category where

open import Agda.Primitive public using (Level; _⊔_; lsuc)
open import Agda.Builtin.Equality public
open import Agda.Builtin.Sigma public

infixr 2 _∙_
infix 1 _⇔_

private
  variable
    i j k : Level
    A : Set i
    B : Set j
    C : Set k
    x y z : A

sym : x ≡ y → y ≡ x
sym refl = refl

_∙_ : x ≡ y → y ≡ z → x ≡ z
refl ∙ h = h

cong : (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : (f : A → B → C) → ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
cong₂ f refl refl = refl

subst : (P : A → Set j) → x ≡ y → P x → P y
subst P refl h = h

record _⇔_ (P : Set i) (Q : Set j) : Set (i ⊔ j) where
  constructor bi
  field
    to : P → Q
    from : Q → P
open _⇔_ public

flip : A ⇔ B → B ⇔ A
flip e = bi (from e) (to e)

chain : A ⇔ B → B ⇔ C → A ⇔ C
chain e f = bi (λ h → to f (to e h)) (λ h → from e (from f h))

-- Chosen finite limits, exponentials and truth. Neither points detecting
-- arrows nor sections of epimorphisms are fields of this structure.
record Base (o h : Level) : Set (lsuc (o ⊔ h)) where
  infixr 15 _≫_
  infixr 20 _⊗_
  field
    Obj : Set o
    Hom : Obj → Obj → Set h
    id : ∀ {X} → Hom X X
    _≫_ : ∀ {X Y Z} → Hom X Y → Hom Y Z → Hom X Z
    idl : ∀ {X Y} (f : Hom X Y) → id ≫ f ≡ f
    idr : ∀ {X Y} (f : Hom X Y) → f ≫ id ≡ f
    assoc : ∀ {X Y Z W} (f : Hom X Y) (g : Hom Y Z) (k : Hom Z W) →
            (f ≫ g) ≫ k ≡ f ≫ g ≫ k
    I : Obj
    bang : ∀ {X} → Hom X I
    terminal : ∀ {X} (f : Hom X I) → f ≡ bang
    _⊗_ : Obj → Obj → Obj
    π₁ : ∀ {X Y} → Hom (X ⊗ Y) X
    π₂ : ∀ {X Y} → Hom (X ⊗ Y) Y
    pair : ∀ {X A B} → Hom X A → Hom X B → Hom X (A ⊗ B)
    p₁ : ∀ {X A B} (x : Hom X A) (y : Hom X B) → pair x y ≫ π₁ ≡ x
    p₂ : ∀ {X A B} (x : Hom X A) (y : Hom X B) → pair x y ≫ π₂ ≡ y
    pη : ∀ {X A B} (z : Hom X (A ⊗ B)) → pair (z ≫ π₁) (z ≫ π₂) ≡ z
    exp : Obj → Obj → Obj
    ev : ∀ {A B} → Hom (exp A B ⊗ A) B
    curry : ∀ {X A B} → Hom (X ⊗ A) B → Hom X (exp A B)
    β : ∀ {X A B} (f : Hom (X ⊗ A) B) → pair (π₁ ≫ curry f) π₂ ≫ ev ≡ f
    η : ∀ {X A B} (g : Hom X (exp A B)) → curry (pair (π₁ ≫ g) π₂ ≫ ev) ≡ g

  Mono : ∀ {S X} → Hom S X → Set (o ⊔ h)
  Mono {S} m = ∀ {Y} (x y : Hom Y S) → x ≫ m ≡ y ≫ m → x ≡ y

  Epi : ∀ {X Y} → Hom X Y → Set (o ⊔ h)
  Epi {Y = Y} e = ∀ {Z} (s t : Hom Y Z) → e ≫ s ≡ e ≫ t → s ≡ t

  Factors : ∀ {S X Y} → Hom S X → Hom Y X → Set h
  Factors {S} {Y = Y} m y = Σ (Hom Y S) (λ z → z ≫ m ≡ y)

  field
    eqObj : ∀ {X Y} → Hom X Y → Hom X Y → Obj
    inc : ∀ {X Y} (f g : Hom X Y) → Hom (eqObj f g) X
    condition : ∀ {X Y} (f g : Hom X Y) → inc f g ≫ f ≡ inc f g ≫ g
    mono : ∀ {X Y} (f g : Hom X Y) → Mono (inc f g)
    factor : ∀ {X Y U} (f g : Hom X Y) (s : Hom U X) →
             s ≫ f ≡ s ≫ g → Factors (inc f g) s
    Ω : Obj
    truth : Hom I Ω

  Pred : Obj → Set h
  Pred X = Hom X Ω

  true : ∀ {X} → Pred X
  true = bang ≫ truth

  Holds : ∀ {X} → Pred X → Set h
  Holds p = p ≡ true

  Classifies : ∀ {S X} → Hom S X → Pred X → Set (o ⊔ h)
  Classifies {X = X} m p = ∀ {U} (s : Hom U X) → Holds (s ≫ p) ⇔ Factors m s

record Elementary (o h : Level) : Set (lsuc (o ⊔ h)) where
  field
    base : Base o h
  open Base base public
  field
    χ : ∀ {S X} (m : Hom S X) → Mono m → Pred X
    spec : ∀ {S X} (m : Hom S X) (mono-m : Mono m) → Classifies m (χ m mono-m)
    unique : ∀ {S X} (m : Hom S X) (mono-m : Mono m) (p : Pred X) →
             Classifies m p → p ≡ χ m mono-m
