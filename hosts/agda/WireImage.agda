{-# OPTIONS --safe --without-K #-}
module WireImage where

-- Generated from TPW/1. Agda independently checks the proof and its complete erasure.
open import Calculus
open import Packet
open import Replay
open import Semantics

Γ : Ctx
Γ =
  ((arr (atom 0) (atom 0)) ∷ [])

laws : List (Fm Γ)
laws =
  ((all {a = (atom 0)} (eq (app (var (vs vz)) (app (var (vs vz)) (var vz))) (app (var (vs vz)) (var
  vz)))) ∷ [])

conclusion : Fm Γ
conclusion =
  (all {a = (atom 0)} (iff (ex {a = (atom 0)} (eq (app (var (vs (vs vz))) (var vz)) (var (vs vz)))) (eq
  (app (var (vs vz)) (var vz)) (var vz))))

bytes : Bytes
bytes =
  (84 ∷ 80 ∷ 1 ∷ 1 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 1
  ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 14 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0
  ∷ 11 ∷ 22 ∷ 3 ∷ 14 ∷ 14 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 16 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷
  1 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 7 ∷
  0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 2 ∷ 3 ∷ 13 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])

derivation : Proof laws conclusion
derivation =
  (gen (equiv (intro (unpack {a = (atom 0)} {p = (eq (app (var (vs (vs vz))) (var vz)) (var (vs vz)))}
  (hyp here) (transport {a = (atom 0)} {x = (app (var (vs (vs vz))) (var vz))} {y = (var (vs vz))} (eq
  (app (var (vs (vs (vs vz)))) (var vz)) (var vz)) (hyp here) (inst {a = (atom 0)} (eq (app (var (vs (vs
  (vs vz)))) (app (var (vs (vs (vs vz)))) (var vz))) (app (var (vs (vs (vs vz)))) (var vz))) (var vz)
  (hyp (there (there here))))))) (intro (witness (var vz) (hyp here)))))

accepted : Accept bytes laws conclusion
accepted = checked derivation refl

interpreted : (I : Nat → Set) (ρ : Model.Env I Γ) →
  Model.Satisfies I laws ρ → Model.TrueAt I conclusion ρ
interpreted = interpret accepted
