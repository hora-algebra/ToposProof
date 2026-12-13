{-# OPTIONS --safe --without-K #-}
module Semantics where

open import Calculus

data Empty : Set where

emptyElim : ∀ {A : Set} → Empty → A
emptyElim ()

data Either (A B : Set) : Set where
  inl : A → Either A B
  inr : B → Either A B

record _⇔_ (A B : Set) : Set where
  constructor bi
  field to : A → B
        from : B → A
open _⇔_ public

idBi : ∀ {A} → A ⇔ A
idBi = bi (λ x → x) (λ x → x)

mapEither : ∀ {A B C D} → (A → C) → (B → D) → Either A B → Either C D
mapEither f g (inl x) = inl (f x)
mapEither f g (inr y) = inr (g y)

substEq : ∀ {A : Set} {x y : A} (P : A → Set) → x ≡ y → P x → P y
substEq P refl px = px

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl h = h

module Model (I : Nat → Set) where
  El : Ty → Set
  El (atom n) = I n
  El one = ⊤
  El (prod a b) = Σ (El a) (λ _ → El b)
  El (arr a b) = El a → El b

  Env : Ctx → Set
  Env Γ = ∀ {a} → Var Γ a → El a

  extend : ∀ {Γ a} → Env Γ → El a → Env (a ∷ Γ)
  extend ρ x vz = x
  extend ρ x (vs j) = ρ j

  val : ∀ {Γ a} → Tm Γ a → Env Γ → El a
  val (var j) ρ = ρ j
  val unit ρ = tt
  val (pair x y) ρ = val x ρ , val y ρ
  val (leftProj x) ρ = fst (val x ρ)
  val (rightProj x) ρ = snd (val x ρ)
  val (app f x) ρ = val f ρ (val x ρ)

  TrueAt : ∀ {Γ} → Fm Γ → Env Γ → Set
  TrueAt top ρ = ⊤
  TrueAt bot ρ = Empty
  TrueAt (eq x y) ρ = val x ρ ≡ val y ρ
  TrueAt (conj p q) ρ = Σ (TrueAt p ρ) (λ _ → TrueAt q ρ)
  TrueAt (disj p q) ρ = Either (TrueAt p ρ) (TrueAt q ρ)
  TrueAt (imp p q) ρ = TrueAt p ρ → TrueAt q ρ
  TrueAt (iff p q) ρ = TrueAt p ρ ⇔ TrueAt q ρ
  TrueAt (all {a} p) ρ = (x : El a) → TrueAt p (extend ρ x)
  TrueAt (ex {a} p) ρ = Σ (El a) (λ x → TrueAt p (extend ρ x))

  record Agrees {Γ Δ} (σ : Sub Γ Δ) (δ : Env Δ) (ρ : Env Γ) : Set where
    constructor agree
    field atVar : ∀ {a} (j : Var Γ a) → val (σ j) δ ≡ ρ j
  open Agrees

  evalSub : ∀ {Γ Δ a} {σ : Sub Γ Δ} {δ : Env Δ} {ρ : Env Γ} → Agrees σ δ ρ →
            (t : Tm Γ a) → val (subT σ t) δ ≡ val t ρ
  evalSub h (var x) = atVar h x
  evalSub h unit = refl
  evalSub h (pair x y) rewrite evalSub h x | evalSub h y = refl
  evalSub h (leftProj x) rewrite evalSub h x = refl
  evalSub h (rightProj x) rewrite evalSub h x = refl
  evalSub h (app f x) rewrite evalSub h f | evalSub h x = refl

  shifted : ∀ {Γ a} {ρ : Env Γ} {x : El a} → Agrees (shift {a = a}) (extend ρ x) ρ
  atVar shifted i = refl

  lifted : ∀ {Γ Δ a} {σ : Sub Γ Δ} {δ : Env Δ} {ρ : Env Γ} → Agrees σ δ ρ →
           (x : El a) → Agrees (lift {a = a} σ) (extend δ x) (extend ρ x)
  atVar (lifted h x) vz = refl
  atVar (lifted {a = a} {σ = σ} {δ} h x) (vs j)
    = trans (evalSub (shifted {a = a} {ρ = δ} {x = x}) (σ j)) (atVar h j)

  substFormula : ∀ {Γ Δ} {σ : Sub Γ Δ} {δ : Env Δ} {ρ : Env Γ} → Agrees σ δ ρ →
                 (p : Fm Γ) → TrueAt (sub σ p) δ ⇔ TrueAt p ρ
  substFormula h top = idBi
  substFormula h bot = idBi
  substFormula h (eq x y) rewrite evalSub h x | evalSub h y = idBi
  substFormula h (conj p q) =
    let u = substFormula h p
        v = substFormula h q
    in bi (λ z → to u (fst z) , to v (snd z))
          (λ z → from u (fst z) , from v (snd z))
  substFormula h (disj p q) =
    let u = substFormula h p
        v = substFormula h q
    in bi (mapEither (to u) (to v)) (mapEither (from u) (from v))
  substFormula h (imp p q) =
    let u = substFormula h p
        v = substFormula h q
    in bi (λ f x → to v (f (from u x))) (λ f x → from v (f (to u x)))
  substFormula h (iff p q) =
    let u = substFormula h p
        v = substFormula h q
    in bi (λ f → bi (λ x → to v (to f (from u x))) (λ x → to u (from f (from v x))))
          (λ f → bi (λ x → from v (to f (to u x))) (λ x → from u (from f (to v x))))
  substFormula h (all p) =
    bi (λ f x → to (substFormula (lifted h x) p) (f x))
       (λ f x → from (substFormula (lifted h x) p) (f x))
  substFormula h (ex p) =
    bi (λ z → fst z , to (substFormula (lifted h (fst z)) p) (snd z))
       (λ z → fst z , from (substFormula (lifted h (fst z)) p) (snd z))

  instanceAt : ∀ {Γ a} (p : Fm (a ∷ Γ)) (x : Tm Γ a) (ρ : Env Γ) →
    TrueAt (sub (single x) p) ρ ⇔ TrueAt p (extend ρ (val x ρ))
  instanceAt p x ρ = substFormula {σ = single x} {δ = ρ} {ρ = extend ρ (val x ρ)}
    (agree λ { vz → refl ; (vs j) → refl }) p

  Satisfies : ∀ {Γ} → List (Fm Γ) → Env Γ → Set
  Satisfies [] ρ = ⊤
  Satisfies (p ∷ H) ρ = Σ (TrueAt p ρ) (λ _ → Satisfies H ρ)

  lookup : ∀ {Γ} {p : Fm Γ} {H} {ρ : Env Γ} → Member p H → Satisfies H ρ → TrueAt p ρ
  lookup here h = fst h
  lookup (there i) h = lookup i (snd h)

  weaken : ∀ {Γ a} (H : List (Fm Γ)) (ρ : Env Γ) (x : El a) → Satisfies H ρ →
           Satisfies (wkH a H) (extend ρ x)
  weaken [] ρ x _ = tt
  weaken {a = a} (p ∷ H) ρ x h =
    from (substFormula (shifted {a = a} {ρ = ρ} {x = x}) p) (fst h) , weaken H ρ x (snd h)

  sound : ∀ {Γ H p} → Proof {Γ} H p → (ρ : Env Γ) → Satisfies H ρ → TrueAt p ρ
  sound (hyp i) ρ h = lookup {ρ = ρ} i h
  sound truth ρ h = tt
  sound (absurd d) ρ h = emptyElim (sound d ρ h)
  sound (intro d) ρ h = λ x → sound d ρ (x , h)
  sound (mp d e) ρ h = sound d ρ h (sound e ρ h)
  sound (both d e) ρ h = sound d ρ h , sound e ρ h
  sound (first d) ρ h = fst (sound d ρ h)
  sound (second d) ρ h = snd (sound d ρ h)
  sound (left d) ρ h = inl (sound d ρ h)
  sound (right d) ρ h = inr (sound d ρ h)
  sound (cases d l r) ρ h with sound d ρ h
  ... | inl x = sound l ρ (x , h)
  ... | inr y = sound r ρ (y , h)
  sound {H = H} (gen d) ρ h = λ x → sound d (extend ρ x) (weaken H ρ x h)
  sound (inst p x d) ρ h = from (instanceAt p x ρ) (sound d ρ h (val x ρ))
  sound (witness {p = p} x d) ρ h = val x ρ , to (instanceAt p x ρ) (sound d ρ h)
  sound {H = H} (unpack {a} {q = q} d e) ρ h with sound d ρ h
  ... | x , px = to (substFormula (shifted {a = a} {ρ = ρ} {x = x}) q)
                       (sound e (extend ρ x) (px , weaken H ρ x h))
  sound same ρ h = refl
  sound (transport {x = x} {y = y} p d e) ρ h =
    from (instanceAt p y ρ) (substEq (λ z → TrueAt p (extend ρ z))
        (sound d ρ h) (to (instanceAt p x ρ) (sound e ρ h)))
  sound projL ρ h = refl
  sound projR ρ h = refl
  sound productEta ρ h = refl
  sound unique ρ h = refl
  sound (equiv d e) ρ h = bi (sound d ρ h) (sound e ρ h)
