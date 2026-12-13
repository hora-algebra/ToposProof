{-# OPTIONS --safe --without-K #-}
module Topos.Arrows where

open import Topos.Category public

module Arrows {o h} (E : Elementary o h) where
  open Elementary E public
  private variable X Y Z A B : Obj

  pre : (s : Hom Y X) {f g : Hom X A} → f ≡ g → s ≫ f ≡ s ≫ g
  pre s = cong (s ≫_)

  post : {s t : Hom Y X} (f : Hom X A) → s ≡ t → s ≫ f ≡ t ≫ f
  post f = cong (_≫ f)

  prod-ext : {u v : Hom X (A ⊗ B)} →
             u ≫ π₁ ≡ v ≫ π₁ → u ≫ π₂ ≡ v ≫ π₂ → u ≡ v
  prod-ext {u = u} {v} e f = sym (pη u) ∙ cong₂ pair e f ∙ pη v

  pair-pull : (s : Hom Y X) (x : Hom X A) (y : Hom X B) →
              s ≫ pair x y ≡ pair (s ≫ x) (s ≫ y)
  pair-pull s x y = prod-ext
    (assoc s (pair x y) π₁ ∙ pre s (p₁ x y) ∙ sym (p₁ _ _))
    (assoc s (pair x y) π₂ ∙ pre s (p₂ x y) ∙ sym (p₂ _ _))

  projections : pair (π₁ {X} {Y}) π₂ ≡ id
  projections = prod-ext (p₁ _ _ ∙ sym (idl π₁)) (p₂ _ _ ∙ sym (idl π₂))

  true-pull : (s : Hom Y X) → Holds (s ≫ true)
  true-pull s = sym (assoc s bang truth) ∙ post truth (terminal _)

  pull : {p : Pred X} → Holds p → (s : Hom Y X) → Holds (s ≫ p)
  pull e s = pre s e ∙ true-pull s

  lift : Hom Y X → (A : Obj) → Hom (Y ⊗ A) (X ⊗ A)
  lift s A = pair (π₁ ≫ s) π₂

  pair-lift : (s : Hom Y X) (u : Hom Z Y) (a : Hom Z A) →
              pair u a ≫ lift s A ≡ pair (u ≫ s) a
  pair-lift s u a = pair-pull (pair u a) _ _ ∙
    cong₂ pair (sym (assoc (pair u a) π₁ s) ∙ post s (p₁ u a)) (p₂ u a)

  app : Hom X (exp A B) → Hom X A → Hom X B
  app f x = pair f x ≫ ev

  app-pull : (s : Hom Y X) (f : Hom X (exp A B)) (x : Hom X A) →
             s ≫ app f x ≡ app (s ≫ f) (s ≫ x)
  app-pull s f x = sym (assoc s (pair f x) ev) ∙ post ev (pair-pull s f x)

  apply-curry : (f : Hom (X ⊗ A) B) (s : Hom Y X) (a : Hom Y A) →
                app (s ≫ curry f) a ≡ pair s a ≫ f
  apply-curry {A = A} f s a =
    post ev (sym (pair-lift (curry f) s a)) ∙
    assoc (pair s a) (lift (curry f) A) ev ∙ pre (pair s a) (β f)

  exp-ext : {f g : Hom X (exp A B)} →
            (∀ {Y} (s : Hom Y X) (a : Hom Y A) → app (s ≫ f) a ≡ app (s ≫ g) a) →
            f ≡ g
  exp-ext {f = f} {g} agree = sym (η f) ∙ cong curry (agree π₁ π₂) ∙ η g

  curry-pull : (s : Hom Y X) (f : Hom (X ⊗ A) B) →
               s ≫ curry f ≡ curry (lift s A ≫ f)
  curry-pull {A = A} s f = exp-ext λ u a →
    cong (λ k → app k a) (sym (assoc u s (curry f))) ∙
    apply-curry f (u ≫ s) a ∙ post f (sym (pair-lift s u a)) ∙
    assoc (pair u a) (lift s A) f ∙ sym (apply-curry (lift s A ≫ f) u a)

  -- The classifier is unique extensionally at all generalized elements.
  through : (f g : Hom X A) (s : Hom Y X) →
            (s ≫ f ≡ s ≫ g) ⇔ Factors (inc f g) s
  through f g s = bi (factor f g s) λ where
    (y , e) → post f (sym e) ∙ assoc y (inc f g) f ∙ pre y (condition f g) ∙
              sym (assoc y (inc f g) g) ∙ post g e

  support : Pred X → Obj
  support p = eqObj p true

  sub : (p : Pred X) → Hom (support p) X
  sub p = inc p true

  sub-spec : (p : Pred X) → Classifies (sub p) p
  sub-spec p s = chain (bi (λ e → e ∙ sym (true-pull s)) (λ e → e ∙ true-pull s))
                       (through p true s)

  pred-ext : {p q : Pred X} →
             (∀ {Y} (s : Hom Y X) → Holds (s ≫ p) ⇔ Holds (s ≫ q)) → p ≡ q
  pred-ext {p = p} {q} eq =
    unique (sub p) (mono p true) p (sub-spec p) ∙
    sym (unique (sub p) (mono p true) q λ s → chain (flip (eq s)) (sub-spec p s))

  equal : Hom X A → Hom X A → Pred X
  equal f g = χ (inc f g) (mono f g)

  equal-at : (f g : Hom X A) (s : Hom Y X) → Holds (s ≫ equal f g) ⇔ (s ≫ f ≡ s ≫ g)
  equal-at f g s = chain (spec (inc f g) (mono f g) s) (flip (through f g s))

  hold-equal : (f g : Hom X A) → Holds (equal f g) ⇔ (f ≡ g)
  hold-equal f g = bi
    (λ e → sym (idl f) ∙ to (equal-at f g id) (idl _ ∙ e) ∙ idl g)
    (λ e → sym (idl _) ∙ from (equal-at f g id) (pre id e))

  equal-pull : (s : Hom Y X) (f g : Hom X A) → s ≫ equal f g ≡ equal (s ≫ f) (s ≫ g)
  equal-pull s f g = pred-ext λ t →
    chain (bi (λ e → assoc t s _ ∙ e) (λ e → sym (assoc t s _) ∙ e))
    (chain (equal-at f g (t ≫ s))
    (chain (bi (λ e → sym (assoc t s f) ∙ e ∙ assoc t s g)
               (λ e → assoc t s f ∙ e ∙ sym (assoc t s g)))
           (flip (equal-at (s ≫ f) (s ≫ g) t))))
