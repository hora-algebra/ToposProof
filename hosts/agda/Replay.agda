{-# OPTIONS --safe --without-K #-}
module Replay where

open import Calculus
open import Semantics
open import Packet
open import Agda.Builtin.Maybe

leaf : Nat → Tree
leaf n = node n []

unary : Nat → Tree → Tree
unary n x = node n (x ∷ [])

binary : Nat → Tree → Tree → Tree
binary n x y = node n (x ∷ y ∷ [])

varNo : ∀ {Γ a} → Var Γ a → Nat
varNo vz = zero
varNo (vs x) = suc (varNo x)

hypNo : ∀ {Γ} {p : Fm Γ} {H} → Member p H → Nat
hypNo here = zero
hypNo (there h) = suc (hypNo h)

typeTree : Ty → Tree
typeTree (atom n) = unary 0 (leaf n)
typeTree one = leaf 1
typeTree (prod a b) = binary 3 (typeTree a) (typeTree b)
typeTree (arr a b) = binary 4 (typeTree a) (typeTree b)

termTree : ∀ {Γ a} → Tm Γ a → Tree
termTree (var j) = unary 0 (leaf (varNo j))
termTree unit = leaf 1
termTree (leftProj x) = unary 4 (termTree x)
termTree (rightProj x) = unary 5 (termTree x)
termTree (pair x y) = binary 6 (termTree x) (termTree y)
termTree (app f x) = binary 7 (termTree f) (termTree x)

formTree : ∀ {Γ} → Fm Γ → Tree
formTree top = leaf 2
formTree bot = leaf 3
formTree (eq x y) = binary 8 (termTree x) (termTree y)
formTree (iff p q) = binary 8 (formTree p) (formTree q)
formTree (conj p q) = binary 9 (formTree p) (formTree q)
formTree (disj p q) = binary 10 (formTree p) (formTree q)
formTree (imp p q) = binary 11 (formTree p) (formTree q)
formTree (all {a} p) = binary 13 (typeTree a) (formTree p)
formTree (ex {a} p) = binary 14 (typeTree a) (formTree p)

proofTree : ∀ {Γ H p} → Proof {Γ} H p → Tree
proofTree (hyp h) = unary 0 (leaf (hypNo h))
proofTree truth = leaf 1
proofTree (absurd p) = unary 2 (proofTree p)
proofTree (intro p) = unary 3 (proofTree p)
proofTree (mp {p} d e) = node 4 (formTree p ∷ proofTree d ∷ proofTree e ∷ [])
proofTree (both d e) = binary 5 (proofTree d) (proofTree e)
proofTree (first {q = q} d) = binary 6 (formTree q) (proofTree d)
proofTree (second {p} d) = binary 7 (formTree p) (proofTree d)
proofTree (left d) = unary 8 (proofTree d)
proofTree (right d) = unary 9 (proofTree d)
proofTree (cases {p} {q} d l r) =
  node 10 (formTree (disj p q) ∷ proofTree d ∷ proofTree l ∷ proofTree r ∷ [])
proofTree (gen d) = unary 11 (proofTree d)
proofTree (inst p x d) = node 12 (formTree (all p) ∷ termTree x ∷ proofTree d ∷ [])
proofTree (witness x d) = binary 13 (termTree x) (proofTree d)
proofTree (unpack {p = p} d e) =
  node 14 (formTree (ex p) ∷ proofTree d ∷ proofTree e ∷ [])
proofTree same = leaf 15
proofTree (transport {x = x} {y = y} p d e) =
  node 16 (termTree x ∷ termTree y ∷ formTree p ∷ proofTree d ∷ proofTree e ∷ [])
proofTree projL = leaf 18
proofTree projR = leaf 18
proofTree productEta = leaf 19
proofTree unique = leaf 20
proofTree (equiv d e) = binary 22 (proofTree d) (proofTree e)

erase : ∀ {Γ H p} → Proof {Γ} H p → Raw
erase {Γ} {H} {p} d = packet (map typeTree Γ) (map formTree H) (formTree p) (proofTree d)

-- A certificate carries its typing derivation. The independent parser must
-- recover the entire erased tree, including hypotheses and proof annotations.
record Accept (bytes : Bytes) {Γ : Ctx} (H : List (Fm Γ)) (p : Fm Γ) : Set where
  constructor checked
  field
    derivation : Proof H p
    matches : decode bytes ≡ just (erase derivation)

interpret : ∀ {bytes Γ H p} → Accept bytes {Γ} H p →
            (I : Nat → Set) (ρ : Model.Env I Γ) →
            Model.Satisfies I H ρ → Model.TrueAt I p ρ
interpret cert I = Model.sound I (Accept.derivation cert)
