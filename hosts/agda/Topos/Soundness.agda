{-# OPTIONS --safe --without-K #-}
module Topos.Soundness where

open import Topos.Substitution public

module Soundness {o h} (E : Elementary o h) (atoms : Nat → Elementary.Obj E) where
  open Substitution E atoms public
  private variable
    X Y : Obj
    Γ : Ctx
    a : Ty
    H : List (Form Γ)
    p q : Form Γ

  record EmptyStack : Set h where
    constructor empty

  Sat : List (Form Γ) → Env Γ X → Set h
  Sat [] ρ = EmptyStack
  Sat (p ∷ H) ρ = Σ (Holds (val p ρ)) (λ _ → Sat H ρ)

  assumption : (ρ : Env Γ X) → Member p H → Sat H ρ → Holds (val p ρ)
  assumption ρ here w = fst w
  assumption ρ (there i) w = assumption ρ i (snd w)

  restrict : (H : List (Form Γ)) (ρ : Env Γ X) (s : Hom Y X) → Sat H ρ → Sat H (along ρ s)
  restrict [] ρ s w = empty
  restrict (p ∷ H) ρ s w =
    (sym (reindex p ρ s) ∙ pull (fst w) s) , restrict H ρ s (snd w)

  weaken : (H : List (Form Γ)) (ρ : Env Γ X) (a : Ty) (x : Hom X (obj a)) →
           Sat H ρ → Sat (shift a H) (extend ρ x)
  weaken [] ρ a x w = empty
  weaken (p ∷ H) ρ a x w = (value-wk {b = a} p ρ x ∙ fst w) , weaken H ρ a x (snd w)

  upstairs : (H : List (Form Γ)) (ρ : Env Γ X) (a : Ty) → Sat H ρ → Sat (shift a H) (up ρ a)
  upstairs H ρ a w = weaken H (along ρ π₁) a π₂ (restrict H ρ π₁ w)

  Entails : List (Form Γ) → Form Γ → Set (o ⊔ h)
  Entails {Γ = Γ} H p = ∀ {X} (ρ : Env Γ X) → Sat H ρ → Holds (val p ρ)

  discharge : (H : List (Form Γ)) (p q : Form Γ) →
              Entails (p ∷ H) q → Entails H (imp p q)
  discharge H p q step ρ w = from (hold-imply _ _) λ Y s hp →
    reindex q ρ s ∙ step (along ρ s) ((sym (reindex p ρ s) ∙ hp) , restrict H ρ s w)

  -- Existential elimination first changes the stage along the cover.
  -- Only the truth of the original conclusion descends.
  local-elim : (H : List (Form Γ)) (p : Form (a ∷ Γ)) (q : Form Γ) →
               Entails (p ∷ shift a H) (wk q) → (ρ : Env Γ X) → Sat H ρ →
               Locally (val p (up ρ a)) → Holds (val q ρ)
  local-elim {a = a} H p q step ρ w (local Y s epi x hp) = descend s epi
    (reindex q ρ s ∙ sym (value-wk {b = a} q (along ρ s) x) ∙
     step (extend (along ρ s) x) ((sym (value-pair p ρ s x) ∙ hp) ,
       weaken H (along ρ s) a x (restrict H ρ s w)))

  -- Induction on the proof, including equality at function and truth-value types.
  sound : Proof {Γ} H p → Entails H p
  sound (hyp i) ρ w = assumption ρ i w
  sound truthI ρ w = refl
  sound (absurd d) ρ w = explosion (sound d ρ w) _
  sound {H = H} (intro {p} {q} d) ρ w = discharge H p q (sound d) ρ w
  sound (applyI d e) ρ w = mp (sound d ρ w) (sound e ρ w)
  sound (both d e) ρ w = from (hold-meet _ _) (sound d ρ w , sound e ρ w)
  sound (first d) ρ w = fst (to (hold-meet _ _) (sound d ρ w))
  sound (second d) ρ w = snd (to (hold-meet _ _) (sound d ρ w))
  sound (leftI d) ρ w = join-left (sound d ρ w) _
  sound (rightI d) ρ w = join-right _ (sound d ρ w)
  sound {H = H} (cases {p} {q} {r} d l k) ρ w = join-elim (sound d ρ w)
    (discharge H p r (sound l) ρ w) (discharge H q r (sound k) ρ w)
  sound {H = H} (gen {a} d) ρ w = from (hold-every _) (sound d (up ρ a) (upstairs H ρ a w))
  sound (inst p x d) ρ w = instantiate p x ρ ∙ sym (at-element p ρ (val x ρ)) ∙
    specialize (sound d ρ w) (val x ρ)
  sound (witness {p = p} x d) ρ w = some-intro (val x ρ)
    (at-element p ρ (val x ρ) ∙ sym (instantiate p x ρ) ∙ sound d ρ w)
  sound {H = H} (unpack {a} {p} {q} d e) ρ w =
    local-elim H p q (sound e) ρ w (to (hold-some (val p (up ρ a))) (sound d ρ w))
  sound same ρ w = from (hold-equal _ _) refl
  sound (transport {x = x} {y} p d e) ρ w = instantiate p y ρ ∙
    cong (λ z → val p (extend ρ z)) (sym (to (hold-equal _ _) (sound d ρ w))) ∙
    sym (instantiate p x ρ) ∙ sound e ρ w
  sound (beta {t = t} {x}) ρ w = from (hold-equal _ _) (beta-value t x ρ)
  sound projL ρ w = from (hold-equal _ _) (p₁ _ _)
  sound projR ρ w = from (hold-equal _ _) (p₂ _ _)
  sound productEta ρ w = from (hold-equal _ _) (pη _)
  sound uniqueI ρ w = from (hold-equal _ _) (terminal _ ∙ sym (terminal _))
  sound {H = H} (ext {a} {f = f} {g} d) ρ w = from (hold-equal _ _)
    (sym (η (val f ρ)) ∙ cong curry
      (sym (apply-value f ρ) ∙ to (hold-equal _ _) (sound d (up ρ a) (upstairs H ρ a w)) ∙
       apply-value g ρ) ∙ η (val g ρ))
  sound (equiv d e) ρ w = from (hold-equal _ _) (pred-ext λ s →
    bi (to (hold-imply _ _) (sound d ρ w) _ s) (to (hold-imply _ _) (sound e ρ w) _ s))

  premises : List (Form Γ) → Pred (context Γ)
  premises [] = true
  premises (p ∷ H) = meet (denote p) (premises H)

  premises-at : (H : List (Form Γ)) (s : Hom X (context Γ)) →
                Holds (s ≫ premises H) ⇔ Sat H (along (taut Γ) s)
  premises-at [] s = bi (λ _ → empty) (λ _ → true-pull s)
  premises-at {Γ = Γ} (p ∷ H) s = bi
    (λ hp → let t = to (hold-meet _ _) (sym (meet-pull s (denote p) (premises H)) ∙ hp)
            in (sym (reindex p (taut Γ) s) ∙ fst t) , to (premises-at H s) (snd t))
    (λ w → meet-pull s (denote p) (premises H) ∙ from (hold-meet _ _)
      ((reindex p (taut Γ) s ∙ fst w) , from (premises-at H s) (snd w)))

  Included : Pred X → Pred X → Set h
  Included p q = Factors (sub q) (sub p)

  inclusion : Proof {Γ} H p → Included (premises H) (denote p)
  inclusion {Γ = Γ} {H} {p} d =
    let s = sub (premises H)
        e = from (sub-spec (premises H) s) (id , idl s)
    in to (sub-spec (denote p) s) (reindex p (taut Γ) s ∙
       sound d (along (taut Γ) s) (to (premises-at H s) e))

  record TheoryModel {Γ} (H : List (Form Γ)) : Set h where
    constructor realize
    field
      operations : Env Γ I
      laws : Sat H operations
  open TheoryModel public

  interpret : Proof {Γ} H p → (M : TheoryModel H) → Holds (val p (operations M))
  interpret d M = sound d (operations M) (laws M)
