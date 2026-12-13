{-# OPTIONS --safe --without-K #-}
module WireSplit where

-- Generated from TPW/1. Agda independently checks the proof and its complete erasure.
open import Calculus
open import Packet
open import Replay
open import Semantics

Γ : Ctx
Γ =
  ((arr (atom 0) (arr (atom 0) (atom 0))) ∷ (arr (atom 0) (arr (atom 0) (atom 0))) ∷ (atom 0) ∷ [])

laws : List (Fm Γ)
laws =
  ((all {a = (atom 0)} (eq (app (app (var (vs (vs vz))) (var (vs (vs (vs vz))))) (var vz)) (var vz))) ∷
  (all {a = (atom 0)} (eq (app (app (var (vs vz)) (var vz)) (var vz)) (var (vs (vs (vs vz)))))) ∷ (all
  {a = (atom 0)} (all {a = (atom 0)} (eq (app (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs vz)))
  (var (vs vz))) (var vz))) (var vz)) (var (vs vz))))) ∷ (all {a = (atom 0)} (all {a = (atom 0)} (eq
  (app (app (var (vs (vs vz))) (app (app (var (vs (vs (vs vz)))) (var (vs vz))) (var vz))) (var vz))
  (var (vs vz))))) ∷ [])

conclusion : Fm Γ
conclusion =
  (all {a = (arr (atom 0) (atom 0))} (imp (all {a = (atom 0)} (all {a = (atom 0)} (eq (app (var (vs (vs
  vz))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var vz))) (app (app (var (vs (vs (vs (vs
  vz))))) (app (var (vs (vs vz))) (var (vs vz)))) (app (var (vs (vs vz))) (var vz)))))) (imp (all {a =
  (atom 0)} (all {a = (atom 0)} (eq (app (var (vs (vs vz))) (app (app (var (vs (vs (vs vz)))) (var (vs
  vz))) (var vz))) (app (app (var (vs (vs (vs vz)))) (app (var (vs (vs vz))) (var (vs vz)))) (app (var
  (vs (vs vz))) (var vz)))))) (imp (all {a = (atom 0)} (eq (app (var (vs vz)) (app (var (vs vz)) (var
  vz))) (app (var (vs vz)) (var vz)))) (conj (all {a = (atom 0)} (conj (conj (eq (app (var (vs vz)) (app
  (app (var (vs (vs vz))) (var vz)) (app (var (vs vz)) (var vz)))) (var (vs (vs (vs (vs vz)))))) (eq
  (app (var (vs vz)) (app (var (vs vz)) (var vz))) (app (var (vs vz)) (var vz)))) (eq (app (app (var (vs
  (vs (vs vz)))) (app (app (var (vs (vs vz))) (var vz)) (app (var (vs vz)) (var vz)))) (app (var (vs
  vz)) (var vz))) (var vz)))) (all {a = (atom 0)} (all {a = (atom 0)} (imp (eq (app (var (vs (vs vz)))
  (var (vs vz))) (var (vs (vs (vs (vs (vs vz))))))) (imp (eq (app (var (vs (vs vz))) (var vz)) (var vz))
  (conj (eq (app (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var
  vz))) (app (var (vs (vs vz))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var vz)))) (var
  (vs vz))) (eq (app (var (vs (vs vz))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var vz)))
  (var vz))))))))))))

bytes : Bytes
bytes =
  (84 ∷ 80 ∷ 1 ∷ 3 ∷ 4 ∷ 0 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 13 ∷ 0
  ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷
  3 ∷ 13 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 13 ∷
  0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 13 ∷ 4 ∷ 0 ∷
  0 ∷ 0 ∷ 0 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷
  4 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷
  3 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷
  0 ∷ 1 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 9 ∷ 13 ∷ 0 ∷ 0 ∷ 9 ∷ 9 ∷ 8 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 2
  ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 8 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷
  7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷ 13 ∷
  0 ∷ 0 ∷ 11 ∷ 8 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 5 ∷ 11 ∷ 8 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 9 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷
  3 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 0 ∷ 2
  ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 11 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 11 ∷ 5 ∷ 5 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0
  ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 8 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷
  0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 16 ∷
  7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0
  ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 16 ∷ 7 ∷ 0 ∷
  1 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0
  ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 2
  ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 15 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0
  ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0
  ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷
  7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 2 ∷
  0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷
  0 ∷ 1 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷
  0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 5 ∷ 11 ∷ 11 ∷ 3 ∷ 3 ∷ 5 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷
  1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0
  ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0
  ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 1 ∷ 0 ∷ 0
  ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 8 ∷ 16 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷
  0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7
  ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 16 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷
  0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 8
  ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 6 ∷ 0
  ∷ 0 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 5 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷
  7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 16
  ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 5 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷
  5 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 15 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷
  0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷
  8 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 0
  ∷ 0 ∷ 1 ∷ 0 ∷ 4 ∷ 15 ∷ 16 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1
  ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷
  7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷
  7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 5 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 4
  ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 16 ∷ 7 ∷ 0 ∷ 2 ∷
  0 ∷ 1 ∷ 0 ∷ 5 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 0 ∷ 7
  ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 15 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 7 ∷ 7
  ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 4
  ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷
  4 ∷ [])

derivation : Proof laws conclusion
derivation =
  (gen (intro (intro (intro (both (gen (both (both (transport {a = (atom 0)} {x = (app (app (var (vs (vs
  vz))) (app (var (vs vz)) (var vz))) (app (var (vs vz)) (var vz)))} {y = (var (vs (vs (vs (vs vz)))))}
  (eq (app (var (vs (vs vz))) (app (app (var (vs (vs (vs vz)))) (var (vs vz))) (app (var (vs (vs vz)))
  (var (vs vz))))) (var vz)) (inst {a = (atom 0)} (eq (app (app (var (vs (vs (vs vz)))) (var vz)) (var
  vz)) (var (vs (vs (vs (vs (vs vz))))))) (app (var (vs vz)) (var vz)) (hyp (there (there (there (there
  here)))))) (transport {a = (atom 0)} {x = (app (app (var (vs (vs vz))) (app (var (vs vz)) (var vz)))
  (app (var (vs vz)) (app (var (vs vz)) (var vz))))} {y = (app (app (var (vs (vs vz))) (app (var (vs
  vz)) (var vz))) (app (var (vs vz)) (var vz)))} (eq (app (var (vs (vs vz))) (app (app (var (vs (vs (vs
  vz)))) (var (vs vz))) (app (var (vs (vs vz))) (var (vs vz))))) (var vz)) (transport {a = (atom 0)} {x
  = (app (var (vs vz)) (app (var (vs vz)) (var vz)))} {y = (app (var (vs vz)) (var vz))} (eq (app (app
  (var (vs (vs (vs vz)))) (app (var (vs (vs vz))) (var (vs vz)))) (app (var (vs (vs vz))) (app (var (vs
  (vs vz))) (var (vs vz))))) (app (app (var (vs (vs (vs vz)))) (app (var (vs (vs vz))) (var (vs vz))))
  (var vz))) (inst {a = (atom 0)} (eq (app (var (vs (vs vz))) (app (var (vs (vs vz))) (var vz))) (app
  (var (vs (vs vz))) (var vz))) (var vz) (hyp here)) same) (inst {a = (atom 0)} (eq (app (var (vs (vs
  vz))) (app (app (var (vs (vs (vs vz)))) (var (vs vz))) (var vz))) (app (app (var (vs (vs (vs vz))))
  (app (var (vs (vs vz))) (var (vs vz)))) (app (var (vs (vs vz))) (var vz)))) (app (var (vs vz)) (var
  vz)) (inst {a = (atom 0)} (all {a = (atom 0)} (eq (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs
  (vs (vs vz))))) (var (vs vz))) (var vz))) (app (app (var (vs (vs (vs (vs vz))))) (app (var (vs (vs (vs
  vz)))) (var (vs vz)))) (app (var (vs (vs (vs vz)))) (var vz))))) (var vz) (hyp (there here)))))) (inst
  {a = (atom 0)} (eq (app (var (vs (vs vz))) (app (var (vs (vs vz))) (var vz))) (app (var (vs (vs vz)))
  (var vz))) (var vz) (hyp here))) (inst {a = (atom 0)} (eq (app (app (var (vs (vs (vs (vs vz))))) (app
  (app (var (vs (vs (vs vz)))) (var (vs vz))) (var vz))) (var vz)) (var (vs vz))) (app (var (vs vz))
  (var vz)) (inst {a = (atom 0)} (all {a = (atom 0)} (eq (app (app (var (vs (vs (vs (vs (vs vz))))))
  (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var vz))) (var vz)) (var (vs vz)))) (var vz)
  (hyp (there (there (there (there (there here)))))))))) (gen (gen (intro (intro (both (transport {a =
  (atom 0)} {x = (app (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz)))
  (var vz))) (var vz))} {y = (var (vs vz))} (eq (app (app (var (vs (vs (vs (vs vz))))) (app (app (var
  (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (var (vs vz)))) (app (var (vs (vs (vs vz)))) (app
  (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (var (vs vz))))) (var vz)) (inst {a = (atom
  0)} (eq (app (app (var (vs (vs (vs (vs vz))))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs
  (vs vz)))) (var vz))) (var vz)) (var (vs (vs vz)))) (var vz) (inst {a = (atom 0)} (all {a = (atom 0)}
  (eq (app (app (var (vs (vs (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs (vs (vs vz))))))) (var
  (vs vz))) (var vz))) (var vz)) (var (vs vz)))) (var (vs vz)) (hyp (there (there (there (there (there
  (there (there (there here))))))))))) (transport {a = (atom 0)} {x = (app (var (vs (vs vz))) (app (app
  (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var vz)))} {y = (var vz)} (eq (app (app (var (vs (vs (vs
  (vs vz))))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (var (vs vz)))) (app (var
  (vs (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (var (vs vz)))))
  (app (app (var (vs (vs (vs (vs vz))))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz))))
  (var (vs vz)))) (var vz))) (transport {a = (atom 0)} {x = (app (var (vs (vs vz))) (var vz))} {y = (var
  vz)} (eq (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz))))
  (var (vs vz)))) (var vz)) (hyp here) (transport {a = (atom 0)} {x = (app (app (var (vs (vs (vs (vs
  vz))))) (var (vs (vs (vs (vs (vs vz))))))) (app (var (vs (vs vz))) (var vz)))} {y = (app (var (vs (vs
  vz))) (var vz))} (eq (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs
  (vs vz)))) (var (vs vz)))) (var vz)) (inst {a = (atom 0)} (eq (app (app (var (vs (vs (vs (vs (vs
  vz)))))) (var (vs (vs (vs (vs (vs (vs vz)))))))) (var vz)) (var vz)) (app (var (vs (vs vz))) (var vz))
  (hyp (there (there (there (there (there here))))))) (transport {a = (atom 0)} {x = (app (app (var (vs
  (vs (vs (vs vz))))) (app (var (vs (vs vz))) (var (vs vz)))) (app (var (vs (vs vz))) (var vz)))} {y =
  (app (app (var (vs (vs (vs (vs vz))))) (var (vs (vs (vs (vs (vs vz))))))) (app (var (vs (vs vz))) (var
  vz)))} (eq (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs
  vz)))) (var (vs vz)))) (var vz)) (transport {a = (atom 0)} {x = (app (var (vs (vs vz))) (var (vs
  vz)))} {y = (var (vs (vs (vs (vs (vs vz))))))} (eq (app (app (var (vs (vs (vs (vs (vs vz)))))) (app
  (var (vs (vs (vs vz)))) (var (vs (vs vz))))) (app (var (vs (vs (vs vz)))) (var (vs vz)))) (app (app
  (var (vs (vs (vs (vs (vs vz)))))) (var vz)) (app (var (vs (vs (vs vz)))) (var (vs vz))))) (hyp (there
  here)) same) (inst {a = (atom 0)} (eq (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs
  vz)))))) (var (vs (vs vz)))) (var vz))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (app (var (vs (vs
  (vs vz)))) (var (vs (vs vz))))) (app (var (vs (vs (vs vz)))) (var vz)))) (var vz) (inst {a = (atom 0)}
  (all {a = (atom 0)} (eq (app (var (vs (vs (vs (vs vz))))) (app (app (var (vs (vs (vs (vs (vs (vs
  vz))))))) (var (vs vz))) (var vz))) (app (app (var (vs (vs (vs (vs (vs (vs vz))))))) (app (var (vs (vs
  (vs (vs vz))))) (var (vs vz)))) (app (var (vs (vs (vs (vs vz))))) (var vz))))) (var (vs vz)) (hyp
  (there (there (there (there here)))))))))) same)) (transport {a = (atom 0)} {x = (app (var (vs (vs
  vz))) (var vz))} {y = (var vz)} (eq (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs
  vz)))))) (var (vs (vs vz)))) (var (vs vz)))) (var vz)) (hyp here) (transport {a = (atom 0)} {x = (app
  (app (var (vs (vs (vs (vs vz))))) (var (vs (vs (vs (vs (vs vz))))))) (app (var (vs (vs vz))) (var
  vz)))} {y = (app (var (vs (vs vz))) (var vz))} (eq (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs
  (vs (vs (vs vz)))))) (var (vs (vs vz)))) (var (vs vz)))) (var vz)) (inst {a = (atom 0)} (eq (app (app
  (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs (vs (vs (vs (vs vz)))))))) (var vz)) (var vz)) (app
  (var (vs (vs vz))) (var vz)) (hyp (there (there (there (there (there here))))))) (transport {a = (atom
  0)} {x = (app (app (var (vs (vs (vs (vs vz))))) (app (var (vs (vs vz))) (var (vs vz)))) (app (var (vs
  (vs vz))) (var vz)))} {y = (app (app (var (vs (vs (vs (vs vz))))) (var (vs (vs (vs (vs (vs vz)))))))
  (app (var (vs (vs vz))) (var vz)))} (eq (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs (vs
  (vs vz)))))) (var (vs (vs vz)))) (var (vs vz)))) (var vz)) (transport {a = (atom 0)} {x = (app (var
  (vs (vs vz))) (var (vs vz)))} {y = (var (vs (vs (vs (vs (vs vz))))))} (eq (app (app (var (vs (vs (vs
  (vs (vs vz)))))) (app (var (vs (vs (vs vz)))) (var (vs (vs vz))))) (app (var (vs (vs (vs vz)))) (var
  (vs vz)))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var vz)) (app (var (vs (vs (vs vz)))) (var (vs
  vz))))) (hyp (there here)) same) (inst {a = (atom 0)} (eq (app (var (vs (vs (vs vz)))) (app (app (var
  (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (var vz))) (app (app (var (vs (vs (vs (vs (vs
  vz)))))) (app (var (vs (vs (vs vz)))) (var (vs (vs vz))))) (app (var (vs (vs (vs vz)))) (var vz))))
  (var vz) (inst {a = (atom 0)} (all {a = (atom 0)} (eq (app (var (vs (vs (vs (vs vz))))) (app (app (var
  (vs (vs (vs (vs (vs (vs vz))))))) (var (vs vz))) (var vz))) (app (app (var (vs (vs (vs (vs (vs (vs
  vz))))))) (app (var (vs (vs (vs (vs vz))))) (var (vs vz)))) (app (var (vs (vs (vs (vs vz))))) (var
  vz))))) (var (vs vz)) (hyp (there (there (there (there here))))))))))))))))))))

accepted : Accept bytes laws conclusion
accepted = checked derivation refl

interpreted : (I : Nat → Set) (ρ : Model.Env I Γ) →
  Model.Satisfies I laws ρ → Model.TrueAt I conclusion ρ
interpreted = interpret accepted
