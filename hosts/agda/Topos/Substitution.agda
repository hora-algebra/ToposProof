{-# OPTIONS --safe --without-K #-}
module Topos.Substitution where

open import Topos.Evaluation public

module Substitution {o h} (E : Elementary o h) (atoms : Nat → Elementary.Obj E) where
  open Evaluation E atoms public
  private variable
    X Y : Obj
    Γ Δ : Ctx
    a b : Ty

  record Substitutes (σ : Sub Γ Δ) (δ : Env Δ X) (ρ : Env Γ X) : Set h where
    constructor agree
    field component : ∀ {a} (i : Var Γ a) → val (σ i) δ ≡ get ρ i
  open Substitutes public

  lift-agreement : ∀ {σ : Sub Γ Δ} {δ : Env Δ X} {ρ} →
                   Substitutes σ δ ρ → (a : Ty) → Substitutes (upS σ) (up δ a) (up ρ a)
  component (lift-agreement e a) vz = refl
  component (lift-agreement {σ = σ} {δ} e a) (vs i) =
    value-wk {b = a} (σ i) (along δ π₁) π₂ ∙ sym (reindex (σ i) δ π₁) ∙ pre π₁ (component e i)

  substitution : ∀ {σ : Sub Γ Δ} {δ : Env Δ X} {ρ} →
                 Substitutes σ δ ρ → (t : Tm Γ a) → val (replace σ t) δ ≡ val t ρ
  substitution e (var i) = component e i
  substitution e unit = refl
  substitution e top = refl
  substitution e bot = refl
  substitution e (proj₁ t) = post π₁ (substitution e t)
  substitution e (proj₂ t) = post π₂ (substitution e t)
  substitution e (pairT t u) = cong₂ pair (substitution e t) (substitution e u)
  substitution e (appT t u) = cong₂ app (substitution e t) (substitution e u)
  substitution e (eq t u) = cong₂ equal (substitution e t) (substitution e u)
  substitution e (conj t u) = cong₂ meet (substitution e t) (substitution e u)
  substitution e (disj t u) = cong₂ join (substitution e t) (substitution e u)
  substitution e (imp t u) = cong₂ imply (substitution e t) (substitution e u)
  substitution e (lam {a} t) = cong curry (substitution (lift-agreement e a) t)
  substitution e (all {a} t) = cong every (substitution (lift-agreement e a) t)
  substitution e (ex {a} t) = cong some (substitution (lift-agreement e a) t)

  instantiate : (t : Tm (a ∷ Γ) b) (x : Tm Γ a) (ρ : Env Γ X) →
                val (replace (single x) t) ρ ≡ val t (extend ρ (val x ρ))
  instantiate t x ρ = substitution {σ = single x} {δ = ρ} {ρ = extend ρ (val x ρ)}
    (agree λ where vz → refl ; (vs i) → refl) t

  at-element : (t : Tm (a ∷ Γ) b) (ρ : Env Γ X) (x : Hom X (obj a)) →
               pair id x ≫ val t (up ρ a) ≡ val t (extend ρ x)
  at-element {a = a} t ρ x = ren-value {r = λ i → i} {s = pair id x} {up ρ a}
    {extend ρ x} (related λ where
      vz → p₂ _ _
      (vs i) → sym (assoc (pair id x) π₁ (get ρ i)) ∙ post (get ρ i) (p₁ id x) ∙ idl _) t ∙
    cong (λ y → val y (extend ρ x)) (ren-id {r = λ i → i} (λ i → refl) t)

  beta-value : (t : Tm (a ∷ Γ) b) (x : Tm Γ a) (ρ : Env Γ X) →
               val (appT (lam t) x) ρ ≡ val (replace (single x) t) ρ
  beta-value {a = a} t x ρ =
    cong (λ k → app k (val x ρ)) (sym (idl _)) ∙ apply-curry (val t (up ρ a)) id (val x ρ) ∙
    at-element t ρ (val x ρ) ∙ sym (instantiate t x ρ)

  apply-value : (f : Tm Γ (arr a b)) (ρ : Env Γ X) →
                val (at-var f) (up ρ a) ≡ app (π₁ ≫ val f ρ) π₂
  apply-value {a = a} f ρ = cong (λ k → app k π₂)
    (value-wk {b = a} f (along ρ π₁) π₂ ∙ sym (reindex f ρ π₁))
