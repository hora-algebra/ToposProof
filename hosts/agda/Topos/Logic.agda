{-# OPTIONS --safe --without-K #-}
module Topos.Logic where

open import Topos.Arrows public

-- Derive the internal connectives from the elementary structure.
module Logic {o h} (E : Elementary o h) where
  open Arrows E public
  private variable X Y Z A : Obj

  meet : Pred X → Pred X → Pred X
  meet p q = equal (pair p q) (pair true true)

  hold-meet : (p q : Pred X) → Holds (meet p q) ⇔ Σ (Holds p) (λ _ → Holds q)
  hold-meet p q = chain (hold-equal _ _) (bi
    (λ e → (sym (p₁ p q) ∙ post π₁ e ∙ p₁ true true) ,
           (sym (p₂ p q) ∙ post π₂ e ∙ p₂ true true))
    (λ w → cong₂ pair (fst w) (snd w)))

  meet-pull : (s : Hom Y X) (p q : Pred X) → s ≫ meet p q ≡ meet (s ≫ p) (s ≫ q)
  meet-pull s p q = equal-pull s _ _ ∙
    cong₂ equal (pair-pull s p q) (pair-pull s true true ∙ cong₂ pair (true-pull s) (true-pull s))

  imply : Pred X → Pred X → Pred X
  imply p q = equal (meet p q) p

  imply-pull : (s : Hom Y X) (p q : Pred X) → s ≫ imply p q ≡ imply (s ≫ p) (s ≫ q)
  imply-pull s p q = equal-pull s _ _ ∙ cong₂ equal (meet-pull s p q) refl

  hold-imply : (p q : Pred X) → Holds (imply p q) ⇔
               ((Y : Obj) (s : Hom Y X) → Holds (s ≫ p) → Holds (s ≫ q))
  hold-imply p q = chain (hold-equal _ _) (bi
    (λ e Y s hp → snd (to (hold-meet _ _) (sym (meet-pull s p q) ∙ pre s e ∙ hp)))
    (λ f → pred-ext λ s → bi
      (λ a → fst (to (hold-meet _ _) (sym (meet-pull s p q) ∙ a)))
      (λ a → meet-pull s p q ∙ from (hold-meet _ _) (a , f _ s a))))

  mp : {p q : Pred X} → Holds (imply p q) → Holds p → Holds q
  mp {p = p} {q} e a = sym (idl q) ∙ to (hold-imply p q) e _ id (idl p ∙ a)

  every : Pred (X ⊗ A) → Pred X
  every p = equal (curry p) (curry true)

  every-pull : (s : Hom Y X) (p : Pred (X ⊗ A)) → s ≫ every p ≡ every (lift s A ≫ p)
  every-pull {A = A} s p = equal-pull s _ _ ∙
    cong₂ equal (curry-pull s p) (curry-pull s true ∙ cong curry (true-pull (lift s A)))

  hold-every : (p : Pred (X ⊗ A)) → Holds (every p) ⇔ Holds p
  hold-every p = chain (hold-equal _ _) (bi
    (λ e → sym (β p) ∙ cong (λ k → app (π₁ ≫ k) π₂) e ∙ β true)
    (cong curry))

  at-every : (p : Pred (X ⊗ A)) (s : Hom Y X) → Holds (s ≫ every p) ⇔
             ((Z : Obj) (t : Hom Z Y) (a : Hom Z A) → Holds (pair (t ≫ s) a ≫ p))
  at-every {A = A} p s = bi
    (λ e Z t a → post p (sym (pair-lift s t a)) ∙ assoc (pair t a) (lift s A) p ∙
                  pull (to (hold-every _) (sym (every-pull s p) ∙ e)) (pair t a))
    (λ f → every-pull s p ∙ from (hold-every _) (f _ π₁ π₂))

  specialize : {p : Pred (X ⊗ A)} → Holds (every p) → (a : Hom X A) →
               Holds (pair id a ≫ p)
  specialize {p = p} e a = pull (to (hold-every p) e) (pair id a)

  bottom : (X : Obj) → Pred X
  bottom X = every (π₂ {X} {Ω})

  bottom-pull : (s : Hom Y X) → s ≫ bottom X ≡ bottom Y
  bottom-pull s = every-pull s π₂ ∙ cong every (p₂ _ _)

  explosion : Holds (bottom X) → (p : Pred X) → Holds p
  explosion h p = sym (p₂ id p) ∙ specialize {p = π₂} h p

  choice-of : Pred X → Pred X → Pred X → Pred X
  choice-of p q r = imply (imply p r) (imply (imply q r) r)

  choice-pull : (s : Hom Y X) (p q r : Pred X) →
                s ≫ choice-of p q r ≡ choice-of (s ≫ p) (s ≫ q) (s ≫ r)
  choice-pull s p q r = imply-pull s _ _ ∙ cong₂ imply (imply-pull s p r)
    (imply-pull s _ r ∙ cong₂ imply (imply-pull s q r) refl)

  join : Pred X → Pred X → Pred X
  join p q = every (choice-of (π₁ ≫ p) (π₁ ≫ q) π₂)

  at-pair : (u : Hom Y X) (a : Hom Y A) (p : Pred X) →
            pair u a ≫ π₁ ≫ p ≡ u ≫ p
  at-pair u a p = sym (assoc (pair u a) π₁ p) ∙ post p (p₁ u a)

  choice-pair : (u : Hom Y X) (r : Pred Y) (p q : Pred X) →
     pair u r ≫ choice-of (π₁ ≫ p) (π₁ ≫ q) π₂ ≡ choice-of (u ≫ p) (u ≫ q) r
  choice-pair u r p q =
    choice-pull (pair u r) (π₁ ≫ p) (π₁ ≫ q) π₂ ∙
    cong₂ (λ a b → choice-of a b (pair u r ≫ π₂)) (at-pair u r p) (at-pair u r q) ∙
    cong (choice-of _ _) (p₂ u r)

  join-pull : (s : Hom Y X) (p q : Pred X) → s ≫ join p q ≡ join (s ≫ p) (s ≫ q)
  join-pull s p q = every-pull s _ ∙ cong every
    (choice-pair (π₁ ≫ s) π₂ p q ∙
     cong₂ (λ a b → choice-of a b π₂) (assoc π₁ s p) (assoc π₁ s q))

  join-left : {p : Pred X} → Holds p → (q : Pred X) → Holds (join p q)
  join-left {p = p} hp q = from (hold-every _) (from (hold-imply _ _) λ Y s f →
    imply-pull s _ π₂ ∙ from (hold-imply _ _) λ Z t _ →
      pull (mp (sym (imply-pull s (π₁ ≫ p) π₂) ∙ f) (pull (pull hp π₁) s)) t)

  join-right : (p : Pred X) {q : Pred X} → Holds q → Holds (join p q)
  join-right p {q} hq = from (hold-every _) (from (hold-imply _ _) λ Y s _ →
    imply-pull s _ π₂ ∙ from (hold-imply _ _) λ Z t f →
      mp (sym (imply-pull t _ _) ∙ pre t (sym (imply-pull s (π₁ ≫ q) π₂)) ∙ f)
        (pull (pull (pull hq π₁) s) t))

  join-elim : {p q r : Pred X} →
              Holds (join p q) → Holds (imply p r) → Holds (imply q r) → Holds r
  join-elim {p = p} {q} {r} h f g = mp (mp u f) g
    where
    u : Holds (choice-of p q r)
    u = sym (cong₂ (λ x y → choice-of x y r) (idl p) (idl q)) ∙
        sym (choice-pair id r p q) ∙ specialize h r
