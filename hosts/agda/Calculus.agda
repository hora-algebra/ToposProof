{-# OPTIONS --safe --without-K #-}
module Calculus where

open import Agda.Builtin.List public
open import Agda.Builtin.Nat public using (Nat; zero; suc)
open import Agda.Builtin.Equality public
open import Agda.Builtin.Sigma public
open import Agda.Builtin.Unit public

-- Data sorts and formulas are separate in this predicative profile.
data Ty : Set where
  atom : Nat → Ty
  one : Ty
  prod arr : Ty → Ty → Ty

Ctx = List Ty

data Var : Ctx → Ty → Set where
  vz : ∀ {Γ a} → Var (a ∷ Γ) a
  vs : ∀ {Γ a b} → Var Γ a → Var (b ∷ Γ) a

data Tm (Γ : Ctx) : Ty → Set where
  var : ∀ {a} → Var Γ a → Tm Γ a
  unit : Tm Γ one
  pair : ∀ {a b} → Tm Γ a → Tm Γ b → Tm Γ (prod a b)
  leftProj : ∀ {a b} → Tm Γ (prod a b) → Tm Γ a
  rightProj : ∀ {a b} → Tm Γ (prod a b) → Tm Γ b
  app : ∀ {a b} → Tm Γ (arr a b) → Tm Γ a → Tm Γ b

data Fm (Γ : Ctx) : Set where
  top bot : Fm Γ
  eq : ∀ {a} → Tm Γ a → Tm Γ a → Fm Γ
  conj disj imp iff : Fm Γ → Fm Γ → Fm Γ
  all ex : ∀ {a} → Fm (a ∷ Γ) → Fm Γ

Sub : Ctx → Ctx → Set
Sub Γ Δ = ∀ {a} → Var Γ a → Tm Δ a

subT : ∀ {Γ Δ a} → Sub Γ Δ → Tm Γ a → Tm Δ a
subT σ (var j) = σ j
subT σ unit = unit
subT σ (pair x y) = pair (subT σ x) (subT σ y)
subT σ (leftProj x) = leftProj (subT σ x)
subT σ (rightProj x) = rightProj (subT σ x)
subT σ (app f x) = app (subT σ f) (subT σ x)

shift : ∀ {Γ a} → Sub Γ (a ∷ Γ)
shift j = var (vs j)

lift : ∀ {Γ Δ a} → Sub Γ Δ → Sub (a ∷ Γ) (a ∷ Δ)
lift σ vz = var vz
lift σ (vs j) = subT shift (σ j)

sub : ∀ {Γ Δ} → Sub Γ Δ → Fm Γ → Fm Δ
sub σ top = top
sub σ bot = bot
sub σ (eq x y) = eq (subT σ x) (subT σ y)
sub σ (conj p q) = conj (sub σ p) (sub σ q)
sub σ (disj p q) = disj (sub σ p) (sub σ q)
sub σ (imp p q) = imp (sub σ p) (sub σ q)
sub σ (iff p q) = iff (sub σ p) (sub σ q)
sub σ (all p) = all (sub (lift σ) p)
sub σ (ex p) = ex (sub (lift σ) p)

single : ∀ {Γ a} → Tm Γ a → Sub (a ∷ Γ) Γ
single x vz = x
single x (vs j) = var j

map : ∀ {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

wkH : ∀ {Γ} (a : Ty) → List (Fm Γ) → List (Fm (a ∷ Γ))
wkH a = map (sub shift)

data Member {Γ : Ctx} (p : Fm Γ) : List (Fm Γ) → Set where
  here : ∀ {H} → Member p (p ∷ H)
  there : ∀ {q H} → Member p H → Member p (q ∷ H)

data Proof {Γ : Ctx} (H : List (Fm Γ)) : Fm Γ → Set where
  hyp : ∀ {p} → Member p H → Proof H p
  truth : Proof H top
  absurd : ∀ {p} → Proof H bot → Proof H p
  intro : ∀ {p q} → Proof (p ∷ H) q → Proof H (imp p q)
  mp : ∀ {p q} → Proof H (imp p q) → Proof H p → Proof H q
  both : ∀ {p q} → Proof H p → Proof H q → Proof H (conj p q)
  first : ∀ {p q} → Proof H (conj p q) → Proof H p
  second : ∀ {p q} → Proof H (conj p q) → Proof H q
  left : ∀ {p q} → Proof H p → Proof H (disj p q)
  right : ∀ {p q} → Proof H q → Proof H (disj p q)
  cases : ∀ {p q r} → Proof H (disj p q) → Proof (p ∷ H) r → Proof (q ∷ H) r → Proof H r
  gen : ∀ {a} {p : Fm (a ∷ Γ)} → Proof (wkH a H) p → Proof H (all p)
  inst : ∀ {a} (p : Fm (a ∷ Γ)) (x : Tm Γ a) → Proof H (all p) → Proof H (sub (single x) p)
  witness : ∀ {a} {p : Fm (a ∷ Γ)} (x : Tm Γ a) → Proof H (sub (single x) p) → Proof H (ex p)
  unpack : ∀ {a} {p : Fm (a ∷ Γ)} {q} → Proof H (ex p) →
           Proof (p ∷ wkH a H) (sub shift q) → Proof H q
  same : ∀ {a} {x : Tm Γ a} → Proof H (eq x x)
  transport : ∀ {a} {x y : Tm Γ a} (p : Fm (a ∷ Γ)) →
              Proof H (eq x y) → Proof H (sub (single x) p) → Proof H (sub (single y) p)
  projL : ∀ {a b} {x : Tm Γ a} {y : Tm Γ b} → Proof H (eq (leftProj (pair x y)) x)
  projR : ∀ {a b} {x : Tm Γ a} {y : Tm Γ b} → Proof H (eq (rightProj (pair x y)) y)
  productEta : ∀ {a b} {x : Tm Γ (prod a b)} → Proof H (eq (pair (leftProj x) (rightProj x)) x)
  unique : ∀ {x y : Tm Γ one} → Proof H (eq x y)
  equiv : ∀ {p q} → Proof H (imp p q) → Proof H (imp q p) → Proof H (iff p q)
