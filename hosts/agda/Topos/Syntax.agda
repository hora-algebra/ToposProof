{-# OPTIONS --safe --without-K #-}
module Topos.Syntax where

open import Agda.Builtin.List public
open import Agda.Builtin.Nat public using (Nat; zero; suc)

-- All objects, including the classifier, are possible domains of maps.
data Ty : Set where
  atom : Nat → Ty
  one prop : Ty
  prod arr : Ty → Ty → Ty

Ctx = List Ty

data Var : Ctx → Ty → Set where
  vz : ∀ {Γ a} → Var (a ∷ Γ) a
  vs : ∀ {Γ a b} → Var Γ a → Var (b ∷ Γ) a

data Tm (Γ : Ctx) : Ty → Set where
  var : ∀ {a} → Var Γ a → Tm Γ a
  unit : Tm Γ one
  top bot : Tm Γ prop
  proj₁ : ∀ {a b} → Tm Γ (prod a b) → Tm Γ a
  proj₂ : ∀ {a b} → Tm Γ (prod a b) → Tm Γ b
  pairT : ∀ {a b} → Tm Γ a → Tm Γ b → Tm Γ (prod a b)
  appT : ∀ {a b} → Tm Γ (arr a b) → Tm Γ a → Tm Γ b
  eq : ∀ {a} → Tm Γ a → Tm Γ a → Tm Γ prop
  conj disj imp : Tm Γ prop → Tm Γ prop → Tm Γ prop
  lam : ∀ {a b} → Tm (a ∷ Γ) b → Tm Γ (arr a b)
  all ex : ∀ {a} → Tm (a ∷ Γ) prop → Tm Γ prop

Form : Ctx → Set
Form Γ = Tm Γ prop

private variable
  Γ Δ : Ctx
  a b : Ty

Ren : Ctx → Ctx → Set
Ren Γ Δ = ∀ {a} → Var Γ a → Var Δ a

upR : Ren Γ Δ → Ren (a ∷ Γ) (a ∷ Δ)
upR r vz = vz
upR r (vs i) = vs (r i)

ren : Ren Γ Δ → Tm Γ a → Tm Δ a
ren r (var i) = var (r i)
ren r unit = unit
ren r top = top
ren r bot = bot
ren r (proj₁ t) = proj₁ (ren r t)
ren r (proj₂ t) = proj₂ (ren r t)
ren r (pairT t u) = pairT (ren r t) (ren r u)
ren r (appT t u) = appT (ren r t) (ren r u)
ren r (eq t u) = eq (ren r t) (ren r u)
ren r (conj t u) = conj (ren r t) (ren r u)
ren r (disj t u) = disj (ren r t) (ren r u)
ren r (imp t u) = imp (ren r t) (ren r u)
ren r (lam t) = lam (ren (upR r) t)
ren r (all t) = all (ren (upR r) t)
ren r (ex t) = ex (ren (upR r) t)

wk : Tm Γ a → Tm (b ∷ Γ) a
wk t = ren vs t

Sub : Ctx → Ctx → Set
Sub Γ Δ = ∀ {a} → Var Γ a → Tm Δ a

upS : Sub Γ Δ → Sub (a ∷ Γ) (a ∷ Δ)
upS σ vz = var vz
upS σ (vs i) = wk (σ i)

replace : Sub Γ Δ → Tm Γ a → Tm Δ a
replace σ (var i) = σ i
replace σ unit = unit
replace σ top = top
replace σ bot = bot
replace σ (proj₁ t) = proj₁ (replace σ t)
replace σ (proj₂ t) = proj₂ (replace σ t)
replace σ (pairT t u) = pairT (replace σ t) (replace σ u)
replace σ (appT t u) = appT (replace σ t) (replace σ u)
replace σ (eq t u) = eq (replace σ t) (replace σ u)
replace σ (conj t u) = conj (replace σ t) (replace σ u)
replace σ (disj t u) = disj (replace σ t) (replace σ u)
replace σ (imp t u) = imp (replace σ t) (replace σ u)
replace σ (lam t) = lam (replace (upS σ) t)
replace σ (all t) = all (replace (upS σ) t)
replace σ (ex t) = ex (replace (upS σ) t)

single : Tm Γ a → Sub (a ∷ Γ) Γ
single x vz = x
single x (vs j) = var j

at-var : Tm Γ (arr a b) → Tm (a ∷ Γ) b
at-var f = appT (wk f) (var vz)

shift : (a : Ty) → List (Form Γ) → List (Form (a ∷ Γ))
shift a [] = []
shift a (p ∷ H) = wk p ∷ shift a H

data Member {Γ : Ctx} (p : Form Γ) : List (Form Γ) → Set where
  here : ∀ {H} → Member p (p ∷ H)
  there : ∀ {q H} → Member p H → Member p (q ∷ H)

data Proof {Γ : Ctx} (H : List (Form Γ)) : Form Γ → Set where
  hyp : ∀ {p} → Member p H → Proof H p
  truthI : Proof H top
  absurd : ∀ {p} → Proof H bot → Proof H p
  intro : ∀ {p q} → Proof (p ∷ H) q → Proof H (imp p q)
  applyI : ∀ {p q} → Proof H (imp p q) → Proof H p → Proof H q
  both : ∀ {p q} → Proof H p → Proof H q → Proof H (conj p q)
  first : ∀ {p q} → Proof H (conj p q) → Proof H p
  second : ∀ {p q} → Proof H (conj p q) → Proof H q
  leftI : ∀ {p q} → Proof H p → Proof H (disj p q)
  rightI : ∀ {p q} → Proof H q → Proof H (disj p q)
  cases : ∀ {p q r} → Proof H (disj p q) → Proof (p ∷ H) r → Proof (q ∷ H) r → Proof H r
  gen : ∀ {a} {p : Form (a ∷ Γ)} → Proof (shift a H) p → Proof H (all p)
  inst : ∀ {a} (p : Form (a ∷ Γ)) (x : Tm Γ a) → Proof H (all p) → Proof H (replace (single x) p)
  witness : ∀ {a} {p : Form (a ∷ Γ)} (x : Tm Γ a) → Proof H (replace (single x) p) → Proof H (ex p)
  unpack : ∀ {a} {p : Form (a ∷ Γ)} {q} → Proof H (ex p) →
           Proof (p ∷ shift a H) (wk q) → Proof H q
  same : ∀ {a} {x : Tm Γ a} → Proof H (eq x x)
  transport : ∀ {a} {x y : Tm Γ a} (p : Form (a ∷ Γ)) →
              Proof H (eq x y) → Proof H (replace (single x) p) → Proof H (replace (single y) p)
  beta : ∀ {a b} {t : Tm (a ∷ Γ) b} {x : Tm Γ a} →
         Proof H (eq (appT (lam t) x) (replace (single x) t))
  projL : ∀ {a b} {x : Tm Γ a} {y : Tm Γ b} → Proof H (eq (proj₁ (pairT x y)) x)
  projR : ∀ {a b} {x : Tm Γ a} {y : Tm Γ b} → Proof H (eq (proj₂ (pairT x y)) y)
  productEta : ∀ {a b} {x : Tm Γ (prod a b)} → Proof H (eq (pairT (proj₁ x) (proj₂ x)) x)
  uniqueI : ∀ {x y : Tm Γ one} → Proof H (eq x y)
  ext : ∀ {a b} {f g : Tm Γ (arr a b)} →
        Proof (shift a H) (eq (at-var f) (at-var g)) → Proof H (eq f g)
  equiv : ∀ {p q} → Proof H (imp p q) → Proof H (imp q p) → Proof H (eq p q)

open import Agda.Builtin.Equality

-- Pointwise identity avoids a function extensionality assumption.
IdRen : Ren Γ Γ → Set
IdRen {Γ} r = ∀ {a} (i : Var Γ a) → r i ≡ i


up-id : {r : Ren Γ Γ} → IdRen r → IdRen (upR {a = a} r)
up-id h vz = refl
up-id h (vs i) rewrite h i = refl

ren-id : {r : Ren Γ Γ} → IdRen r → (t : Tm Γ a) → ren r t ≡ t
ren-id h (var i) rewrite h i = refl
ren-id h unit = refl
ren-id h top = refl
ren-id h bot = refl
ren-id h (proj₁ t) rewrite ren-id h t = refl
ren-id h (proj₂ t) rewrite ren-id h t = refl
ren-id h (pairT t u) rewrite ren-id h t | ren-id h u = refl
ren-id h (appT t u) rewrite ren-id h t | ren-id h u = refl
ren-id h (eq t u) rewrite ren-id h t | ren-id h u = refl
ren-id h (conj t u) rewrite ren-id h t | ren-id h u = refl
ren-id h (disj t u) rewrite ren-id h t | ren-id h u = refl
ren-id h (imp t u) rewrite ren-id h t | ren-id h u = refl
ren-id h (lam t) rewrite ren-id (up-id h) t = refl
ren-id h (all t) rewrite ren-id (up-id h) t = refl
ren-id h (ex t) rewrite ren-id (up-id h) t = refl
