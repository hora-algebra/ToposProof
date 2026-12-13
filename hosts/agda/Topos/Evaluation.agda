{-# OPTIONS --safe --without-K #-}
module Topos.Evaluation where

open import Topos.Syntax public
open import Topos.Existence public

module Evaluation {o h} (E : Elementary o h) (atoms : Nat → Elementary.Obj E) where
  open Existence E public
  private variable
    X Y Z : Obj
    Γ Δ : Ctx
    a b : Ty

  obj : Ty → Obj
  obj (atom i) = atoms i
  obj one = I
  obj prop = Ω
  obj (prod a b) = obj a ⊗ obj b
  obj (arr a b) = exp (obj a) (obj b)

  record Env (Γ : Ctx) (X : Obj) : Set h where
    constructor env
    field get : ∀ {a} → Var Γ a → Hom X (obj a)
  open Env public

  along : Env Γ X → Hom Y X → Env Γ Y
  get (along ρ s) i = s ≫ get ρ i

  extend : Env Γ X → Hom X (obj a) → Env (a ∷ Γ) X
  get (extend ρ x) vz = x
  get (extend ρ x) (vs i) = get ρ i

  up : Env Γ X → (a : Ty) → Env (a ∷ Γ) (X ⊗ obj a)
  up ρ a = extend (along ρ π₁) π₂

  context : Ctx → Obj
  context [] = I
  context (a ∷ Γ) = context Γ ⊗ obj a

  taut : (Γ : Ctx) → Env Γ (context Γ)
  get (taut []) ()
  get (taut (a ∷ Γ)) i = get (up (taut Γ) a) i

  val : Tm Γ a → Env Γ X → Hom X (obj a)
  val (var i) ρ = get ρ i
  val unit ρ = bang
  val top ρ = true
  val bot ρ = bottom _
  val (proj₁ t) ρ = val t ρ ≫ π₁
  val (proj₂ t) ρ = val t ρ ≫ π₂
  val (pairT t u) ρ = pair (val t ρ) (val u ρ)
  val (appT t u) ρ = app (val t ρ) (val u ρ)
  val (eq t u) ρ = equal (val t ρ) (val u ρ)
  val (conj t u) ρ = meet (val t ρ) (val u ρ)
  val (disj t u) ρ = join (val t ρ) (val u ρ)
  val (imp t u) ρ = imply (val t ρ) (val u ρ)
  val (lam {a} t) ρ = curry (val t (up ρ a))
  val (all {a} p) ρ = every (val p (up ρ a))
  val (ex {a} p) ρ = some (val p (up ρ a))

  denote : Tm Γ a → Hom (context Γ) (obj a)
  denote {Γ = Γ} t = val t (taut Γ)

  -- Renamings may act simultaneously with a map between stages.
  record Pull (r : Ren Γ Δ) (s : Hom Y X) (ρ : Env Γ X) (δ : Env Δ Y) : Set h where
    constructor related
    field at : ∀ {a} (i : Var Γ a) → s ≫ get ρ i ≡ get δ (r i)
  open Pull public

  lifted : ∀ {r : Ren Γ Δ} {s : Hom Y X} {ρ δ} → Pull r s ρ δ → (a : Ty) →
           Pull (upR r) (lift s (obj a)) (up ρ a) (up δ a)
  at (lifted e a) vz = p₂ _ _
  at (lifted {s = s} {ρ} e a) (vs i) =
    sym (assoc (lift s (obj a)) π₁ (get ρ i)) ∙
    post (get ρ i) (p₁ _ _) ∙ assoc π₁ s (get ρ i) ∙ pre π₁ (at e i)

  ren-value : ∀ {r : Ren Γ Δ} {s : Hom Y X} {ρ δ} →
              Pull r s ρ δ → (t : Tm Γ a) → s ≫ val t ρ ≡ val (ren r t) δ
  ren-value e (var i) = at e i
  ren-value e unit = terminal _
  ren-value e top = true-pull _
  ren-value e bot = bottom-pull _
  ren-value e (proj₁ t) = sym (assoc _ _ _) ∙ post π₁ (ren-value e t)
  ren-value e (proj₂ t) = sym (assoc _ _ _) ∙ post π₂ (ren-value e t)
  ren-value e (pairT t u) = pair-pull _ _ _ ∙ cong₂ pair (ren-value e t) (ren-value e u)
  ren-value e (appT t u) = app-pull _ _ _ ∙ cong₂ app (ren-value e t) (ren-value e u)
  ren-value e (eq t u) = equal-pull _ _ _ ∙ cong₂ equal (ren-value e t) (ren-value e u)
  ren-value e (conj t u) = meet-pull _ _ _ ∙ cong₂ meet (ren-value e t) (ren-value e u)
  ren-value e (disj t u) = join-pull _ _ _ ∙ cong₂ join (ren-value e t) (ren-value e u)
  ren-value e (imp t u) = imply-pull _ _ _ ∙ cong₂ imply (ren-value e t) (ren-value e u)
  ren-value e (lam {a} t) = curry-pull _ _ ∙ cong curry (ren-value (lifted e a) t)
  ren-value e (all {a} t) = every-pull _ _ ∙ cong every (ren-value (lifted e a) t)
  ren-value e (ex {a} t) = some-pull _ _ ∙ cong some (ren-value (lifted e a) t)

  reindex : (t : Tm Γ a) (ρ : Env Γ X) (s : Hom Y X) → s ≫ val t ρ ≡ val t (along ρ s)
  reindex t ρ s = ren-value {r = λ i → i} {s = s} {ρ} {along ρ s} (related λ i → refl) t ∙
    cong (λ x → val x (along ρ s)) (ren-id {r = λ i → i} (λ i → refl) t)

  value-wk : (t : Tm Γ a) (ρ : Env Γ X) (x : Hom X (obj b)) →
             val (wk t) (extend {a = b} ρ x) ≡ val t ρ
  value-wk {b = b} t ρ x = sym (ren-value {r = vs} {s = id} {ρ} {extend {a = b} ρ x}
    (related λ i → idl _) t) ∙ idl _

  value-pair : (t : Tm (a ∷ Γ) b) (ρ : Env Γ X) (s : Hom Y X) (x : Hom Y (obj a)) →
               pair s x ≫ val t (up ρ a) ≡ val t (extend (along ρ s) x)
  value-pair {a = a} t ρ s x = ren-value {r = λ i → i} {s = pair s x} {up ρ a}
    {extend (along ρ s) x} (related λ where
      vz → p₂ _ _
      (vs i) → sym (assoc (pair s x) π₁ (get ρ i)) ∙ post (get ρ i) (p₁ s x)) t ∙
    cong (λ y → val y (extend (along ρ s) x)) (ren-id {r = λ i → i} (λ i → refl) t)
