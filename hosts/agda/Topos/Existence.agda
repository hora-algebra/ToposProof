{-# OPTIONS --safe --without-K #-}
module Topos.Existence where

open import Topos.Logic public

module Existence {o h} (E : Elementary o h) where
  open Logic E public
  private variable X Y Z A B : Obj

  lift-comp : (s : Hom Y X) (t : Hom Z Y) (A : Obj) →
              lift t A ≫ lift s A ≡ lift (t ≫ s) A
  lift-comp s t A = pair-lift s (π₁ ≫ t) π₂ ∙ cong₂ pair (assoc π₁ t s) refl

  lift-id : lift (id {X}) A ≡ id
  lift-id = cong₂ pair (idr π₁) refl ∙ projections

  -- A truth value bounds the family when it follows from every instance.
  upper : Pred (X ⊗ A) → Pred X → Pred X
  upper p r = every (imply p (π₁ ≫ r))

  upper-pull : (s : Hom Y X) (p : Pred (X ⊗ A)) (r : Pred X) →
               s ≫ upper p r ≡ upper (lift s A ≫ p) (s ≫ r)
  upper-pull {A = A} s p r = every-pull s _ ∙ cong every
    (imply-pull (lift s A) p _ ∙ cong₂ imply refl (at-pair (π₁ ≫ s) π₂ r ∙ assoc π₁ s r))

  bound : Pred (X ⊗ A) → Pred (X ⊗ Ω)
  bound {A = A} p = upper (lift π₁ A ≫ p) π₂

  bound-at : (p : Pred (X ⊗ A)) (s : Hom Y (X ⊗ Ω)) →
             s ≫ bound p ≡ upper (lift (s ≫ π₁) A ≫ p) (s ≫ π₂)
  bound-at {A = A} p s = upper-pull s _ π₂ ∙
    cong₂ upper (sym (assoc (lift s A) (lift π₁ A) p) ∙ post p (lift-comp π₁ s A)) refl

  bound-pair : (p : Pred (X ⊗ A)) (u : Hom Y X) (r : Pred Y) →
               pair u r ≫ bound p ≡ upper (lift u A ≫ p) r
  bound-pair {A = A} p u r = bound-at p (pair u r) ∙
    cong₂ upper (cong (λ k → lift k A ≫ p) (p₁ u r)) (p₂ u r)

  some : Pred (X ⊗ A) → Pred X
  some p = every (imply (bound p) π₂)

  some-pull : (s : Hom Y X) (p : Pred (X ⊗ A)) →
              s ≫ some p ≡ some (lift s A ≫ p)
  some-pull {A = A} s p = every-pull s _ ∙ cong every
    (imply-pull (lift s Ω) (bound p) π₂ ∙ cong₂ imply
      (bound-pair p (π₁ ≫ s) π₂ ∙ cong₂ upper
       (post p (sym (lift-comp s π₁ A)) ∙ assoc (lift π₁ A) (lift s A) p) refl)
      (p₂ _ _))

  upper-elim : {p : Pred (X ⊗ A)} {r : Pred X} → Holds (upper p r) →
               (a : Hom X A) → Holds (pair id a ≫ p) → Holds r
  upper-elim {p = p} {r} h a hp =
    sym (idl r) ∙ sym (at-pair id a r) ∙
    mp (sym (imply-pull (pair id a) p _) ∙ specialize h a) hp

  some-intro : {p : Pred (X ⊗ A)} → (a : Hom X A) → Holds (pair id a ≫ p) → Holds (some p)
  some-intro {A = A} {p} a hp = from (hold-every _) (from (hold-imply _ _) λ Y s e →
    let u = s ≫ π₁
        x = u ≫ a
    in upper-elim (sym (bound-at p s) ∙ e) x
         (sym (assoc (pair id x) (lift u A) p) ∙
          post p (pair-lift u id x ∙ cong₂ pair (idl u ∙ sym (idr u)) refl ∙
                  sym (pair-pull u id a)) ∙ assoc u (pair id a) p ∙ pull hp u))

  some-elim : {p : Pred (X ⊗ A)} {r : Pred X} →
              Holds (some p) → Holds (imply p (π₁ ≫ r)) → Holds r
  some-elim {p = p} {r} h step = mp test (from (hold-every _) step)
    where
    test : Holds (imply (upper p r) r)
    test = sym (imply-pull (pair id r) (bound p) π₂ ∙ cong₂ imply
      (bound-pair p id r ∙ cong₂ upper (post p lift-id ∙ idl p) refl) (p₂ _ _)) ∙
      specialize h r

  -- A valid existential supplies a witness on the support of the predicate.
  -- No section of the projection from that support is required.
  record Locally {X A} (p : Pred (X ⊗ A)) : Set (o ⊔ h) where
    constructor local
    field
      domain : Obj
      cover : Hom domain X
      covers : Epi cover
      element : Hom domain A
      realizes : Holds (pair cover element ≫ p)

  projection-epi : {p : Pred (X ⊗ A)} → Holds (some p) → Epi (sub p ≫ π₁)
  projection-epi {X = X} {A} {p} h {Z} f g e =
    to (hold-equal f g) (some-elim {r = equal f g} h (from (hold-imply _ _) step))
    where
    m = sub p ≫ π₁
    step : (Y : Obj) (s : Hom Y (X ⊗ A)) → Holds (s ≫ p) → Holds (s ≫ π₁ ≫ equal f g)
    step Y s hs with to (sub-spec p s) hs
    ... | k , eq =
      let l = post π₁ (sym eq) ∙ assoc k (sub p) π₁
      in sym (assoc s π₁ _) ∙ from (equal-at f g (s ≫ π₁))
          (post f l ∙ assoc k m f ∙ pre k e ∙ sym (assoc k m g) ∙ post g (sym l))

  descend : {r : Pred X} (s : Hom Y X) → Epi s → Holds (s ≫ r) → Holds r
  descend {r = r} s epi e = epi r true (e ∙ sym (true-pull s))

  hold-some : (p : Pred (X ⊗ A)) → Holds (some p) ⇔ Locally p
  hold-some {A = A} p = bi
    (λ e → local (support p) (sub p ≫ π₁) (projection-epi e) (sub p ≫ π₂)
      (post p (pη (sub p)) ∙ from (sub-spec p (sub p)) (id , idl _)))
    λ where
      (local Y s epi a hs) → descend s epi (some-pull s p ∙ some-intro a
        (sym (assoc (pair id a) (lift s A) p) ∙
         post p (pair-lift s id a ∙ cong₂ pair (idl s) refl) ∙ hs))
