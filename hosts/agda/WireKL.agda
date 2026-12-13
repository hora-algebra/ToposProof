{-# OPTIONS --safe --without-K #-}
module WireKL where

-- Generated from TPW/1. Agda independently checks the proof and its complete erasure.
open import Calculus
open import Packet
open import Replay
open import Semantics

Γ : Ctx
Γ =
  ((arr (atom 1) (arr (atom 1) (atom 1))) ∷ (arr (atom 0) (atom 1)) ∷ (arr (atom 1) (arr (atom 1) (atom
  1))) ∷ (arr (atom 1) (atom 1)) ∷ (atom 1) ∷ (atom 1) ∷ [])

laws : List (Fm Γ)
laws =
  ((all {a = (atom 1)} (all {a = (atom 1)} (all {a = (atom 1)} (eq (app (app (var (vs (vs (vs (vs (vs
  vz)))))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs vz)))) (var (vs vz))) (var vz))) (app (app
  (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (var (vs
  vz)))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (var vz))))))) ∷ (all {a =
  (atom 1)} (eq (app (app (var (vs vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))) (var vz)) (var vz))) ∷
  (all {a = (atom 1)} (eq (app (app (var (vs vz)) (app (var (vs (vs (vs (vs vz))))) (var vz))) (var vz))
  (var (vs (vs (vs (vs (vs (vs vz))))))))) ∷ (all {a = (atom 1)} (all {a = (atom 1)} (all {a = (atom 1)}
  (eq (app (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs vz)))) (var (vs (vs vz)))) (var (vs
  vz)))) (var vz)) (app (app (var (vs (vs (vs vz)))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs
  vz)))) (var (vs vz))) (var vz))))))) ∷ (conj (all {a = (arr (atom 0) (atom 1))} (ex {a = (atom 1)} (ex
  {a = (atom 1)} (all {a = (atom 0)} (eq (app (var (vs (vs (vs vz)))) (var vz)) (app (app (var (vs (vs
  (vs (vs vz))))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs (vs vz))))))) (app (var (vs (vs
  (vs (vs (vs vz)))))) (var vz))) (var (vs vz))))))))) (all {a = (atom 1)} (all {a = (atom 1)} (all {a =
  (atom 1)} (all {a = (atom 1)} (imp (all {a = (atom 0)} (eq (app (app (var (vs (vs (vs (vs (vs vz))))))
  (var (vs (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs (vs (vs (vs vz)))))))) (app (var (vs (vs
  (vs (vs (vs (vs vz))))))) (var vz))) (var (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs (vs
  vz)))))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs (vs (vs vz)))))))) (app (var (vs (vs
  (vs (vs (vs (vs vz))))))) (var vz))) (var (vs vz)))))) (conj (eq (var (vs (vs (vs vz)))) (var (vs
  vz))) (eq (var (vs (vs vz))) (var vz))))))))) ∷ [])

conclusion : Fm Γ
conclusion =
  (all {a = (atom 1)} (imp (all {a = (atom 0)} (eq (app (app (var (vs (vs (vs (vs vz))))) (app (var (vs
  (vs (vs vz)))) (var vz))) (var (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (eq (var vz)
  (var (vs (vs (vs (vs (vs (vs vz))))))))))

bytes : Bytes
bytes =
  (84 ∷ 80 ∷ 1 ∷ 6 ∷ 4 ∷ 0 ∷ 1 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 4 ∷ 0 ∷ 1 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷
  4 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 5 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷
  2 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0
  ∷ 2 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 1
  ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7
  ∷ 0 ∷ 3 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 9 ∷ 13 ∷ 4 ∷
  0 ∷ 0 ∷ 0 ∷ 1 ∷ 14 ∷ 0 ∷ 1 ∷ 14 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 2 ∷
  7 ∷ 7 ∷ 0 ∷ 6 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 11 ∷
  13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0
  ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 9 ∷ 8 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 8 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷
  1 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 8 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 4 ∷
  13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 0 ∷ 6 ∷ 3 ∷ 4 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1
  ∷ 13 ∷ 0 ∷ 1 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 3
  ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 9 ∷ 8 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 8 ∷ 0 ∷
  2 ∷ 0 ∷ 0 ∷ 3 ∷ 4 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷
  0 ∷ 5 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 7 ∷ 7
  ∷ 0 ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 8 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 3 ∷ 11 ∷ 3 ∷ 4 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 7
  ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷
  0 ∷ 0 ∷ 7 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 4
  ∷ 0 ∷ 0 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 8 ∷ 0 ∷ 1 ∷ 0 ∷
  0 ∷ 0 ∷ 6 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 9 ∷ 7 ∷ 7 ∷ 0 ∷ 6
  ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 8 ∷
  0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷
  5 ∷ 0 ∷ 10 ∷ 7 ∷ 7 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 7 ∷ 7 ∷ 0
  ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 8 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷
  1 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷
  0 ∷ 6 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 8 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 0 ∷ 1 ∷ 11 ∷
  16 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 7 ∷ 8 ∷ 7 ∷ 7
  ∷ 0 ∷ 3 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 8 ∷ 0 ∷ 0 ∷ 16 ∷ 0 ∷
  7 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 7 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 0
  ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 7 ∷ 8 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷
  1 ∷ 0 ∷ 8 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 0 ∷ 0 ∷ 8 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷
  15 ∷ 12 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 8 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 15 ∷ 11
  ∷ 11 ∷ 11 ∷ 11 ∷ 3 ∷ 7 ∷ 8 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 4 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷
  7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 12
  ∷ 13 ∷ 0 ∷ 1 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 5 ∷ 7 ∷ 7 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 0 ∷ 4
  ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 9 ∷ 8 ∷ 0 ∷ 4 ∷ 0 ∷ 2 ∷ 8 ∷ 0 ∷
  3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 7 ∷ 0 ∷ 6 ∷ 7 ∷ 7
  ∷ 0 ∷ 9 ∷ 7 ∷ 0 ∷ 8 ∷ 0 ∷ 0 ∷ 0 ∷ 5 ∷ 7 ∷ 7 ∷ 0 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 9 ∷ 7 ∷ 0 ∷ 8 ∷ 0 ∷ 0 ∷ 0 ∷
  1 ∷ 9 ∷ 8 ∷ 0 ∷ 5 ∷ 0 ∷ 1 ∷ 8 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 11
  ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 8 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 10 ∷ 7 ∷ 0 ∷ 9 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 8
  ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 10 ∷ 7 ∷ 0 ∷ 9 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 9 ∷ 8 ∷ 0 ∷ 6 ∷ 0 ∷ 1 ∷ 8 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷
  2 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 11 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 9 ∷ 0 ∷
  4 ∷ 7 ∷ 7 ∷ 0 ∷ 11 ∷ 7 ∷ 0 ∷ 10 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 9 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 11 ∷ 7 ∷ 0 ∷ 10
  ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 9 ∷ 8 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 8 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 13 ∷ 4 ∷ 0 ∷
  0 ∷ 0 ∷ 1 ∷ 14 ∷ 0 ∷ 1 ∷ 14 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 2 ∷ 7 ∷
  7 ∷ 0 ∷ 6 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 5 ∷ 11 ∷ 16 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 8 ∷
  0 ∷ 0 ∷ 0 ∷ 7 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0
  ∷ 6 ∷ 8 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 3
  ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 0 ∷ 1 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷
  6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0
  ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 8 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷
  6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 0 ∷ 6 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 7 ∷ 0
  ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷
  0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 0 ∷ 0 ∷
  0 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 0 ∷ 2 ∷ 15 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷
  3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7
  ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷
  6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 8 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 4
  ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷
  7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6
  ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 8 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 7 ∷ 0 ∷
  4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷
  8 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1
  ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷
  0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷
  7 ∷ 0 ∷ 3 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 8 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 3
  ∷ 7 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷
  0 ∷ 6 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 2 ∷ 0 ∷ 1
  ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷
  0 ∷ 6 ∷ 0 ∷ 3 ∷ 15 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷
  0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0
  ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 8 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷
  0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 8 ∷ 7 ∷ 7 ∷ 0
  ∷ 2 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷
  0 ∷ 5 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 6 ∷ 0
  ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷
  4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 0 ∷ 0 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 7 ∷ 0 ∷
  0 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 12 ∷ 13 ∷
  0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 7 ∷ 7
  ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 5 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 13 ∷
  0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 2 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0
  ∷ 2 ∷ 0 ∷ 1 ∷ 7 ∷ 7 ∷ 0 ∷ 6 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 16 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 6 ∷ 0 ∷
  6 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 0 ∷ 6 ∷ 0
  ∷ 6 ∷ 0 ∷ 6 ∷ 8 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 7 ∷ 0 ∷ 7 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 0 ∷ 7
  ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 0 ∷ 1 ∷ 15 ∷ 15 ∷ 15 ∷ 16 ∷ 7 ∷ 7 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 4 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷
  0 ∷ 0 ∷ 6 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 0 ∷ 6 ∷ 8 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 5 ∷ 7 ∷ 7 ∷ 0
  ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ 0 ∷ 7 ∷ 12 ∷ 13 ∷ 0 ∷ 1 ∷ 8 ∷ 7 ∷ 7 ∷ 0 ∷ 2 ∷ 7 ∷ 0 ∷ 5
  ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 7 ∷ 7 ∷ 7 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ 0 ∷ 2 ∷ 15 ∷ 15 ∷ [])

derivation : Proof laws conclusion
derivation =
  (mp {p = (all {a = (atom 1)} (eq (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs
  (vs vz)))))))) (var (vs (vs (vs (vs (vs (vs vz)))))))))} (intro (mp {p = (all {a = (atom 1)} (all {a =
  (atom 1)} (all {a = (atom 1)} (all {a = (atom 1)} (imp (all {a = (atom 0)} (eq (app (app (var (vs (vs
  (vs (vs (vs vz)))))) (var (vs (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs (vs (vs (vs
  vz)))))))) (app (var (vs (vs (vs (vs (vs (vs vz))))))) (var vz))) (var (vs (vs (vs vz)))))) (app (app
  (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs (vs (vs
  vz)))))))) (app (var (vs (vs (vs (vs (vs (vs vz))))))) (var vz))) (var (vs vz)))))) (conj (eq (var (vs
  (vs (vs vz)))) (var (vs vz))) (eq (var (vs (vs vz))) (var vz))))))))} (intro (mp {p = (all {a = (atom
  1)} (all {a = (atom 1)} (all {a = (atom 1)} (all {a = (atom 1)} (imp (all {a = (atom 0)} (eq (app (app
  (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs (vs (vs
  (vs vz)))))))) (app (var (vs (vs (vs (vs (vs (vs vz))))))) (var vz))) (var (vs (vs (vs vz)))))) (app
  (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs (vs (vs
  vz)))))))) (app (var (vs (vs (vs (vs (vs (vs vz))))))) (var vz))) (var (vs vz)))))) (eq (var (vs (vs
  vz))) (var vz)))))))} (intro (gen (intro (mp {p = (all {a = (atom 0)} (eq (app (app (var (vs (vs vz)))
  (var (vs (vs (vs (vs (vs (vs (vs vz))))))))) (app (app (var (vs (vs (vs (vs vz))))) (app (var (vs (vs
  (vs vz)))) (var vz))) (var (vs vz)))) (app (app (var (vs (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs
  vz))))))))) (app (app (var (vs (vs (vs (vs vz))))) (app (var (vs (vs (vs vz)))) (var vz))) (var (vs
  (vs (vs (vs (vs (vs (vs vz))))))))))))} (inst {a = (atom 1)} (imp (all {a = (atom 0)} (eq (app (app
  (var (vs (vs (vs vz)))) (var (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (app (app (var (vs (vs (vs
  (vs (vs vz)))))) (app (var (vs (vs (vs (vs vz))))) (var vz))) (var (vs (vs vz))))) (app (app (var (vs
  (vs (vs vz)))) (var (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (app (app (var (vs (vs (vs (vs (vs
  vz)))))) (app (var (vs (vs (vs (vs vz))))) (var vz))) (var (vs vz)))))) (eq (var (vs vz)) (var vz)))
  (var (vs (vs (vs (vs (vs (vs vz))))))) (inst {a = (atom 1)} (all {a = (atom 1)} (imp (all {a = (atom
  0)} (eq (app (app (var (vs (vs (vs (vs vz))))) (var (vs (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))))
  (app (app (var (vs (vs (vs (vs (vs (vs vz))))))) (app (var (vs (vs (vs (vs (vs vz)))))) (var vz)))
  (var (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs (vs vz)))) (app (app (var
  (vs (vs (vs (vs (vs (vs vz))))))) (app (var (vs (vs (vs (vs (vs vz)))))) (var vz))) (var (vs vz))))))
  (eq (var (vs (vs vz))) (var vz)))) (var (vs (vs (vs (vs (vs (vs vz))))))) (inst {a = (atom 1)} (all {a
  = (atom 1)} (all {a = (atom 1)} (imp (all {a = (atom 0)} (eq (app (app (var (vs (vs (vs (vs (vs
  vz)))))) (var (vs (vs (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))))) (app (app (var (vs (vs (vs (vs
  (vs (vs (vs vz)))))))) (app (var (vs (vs (vs (vs (vs (vs vz))))))) (var vz))) (var (vs (vs (vs
  vz)))))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs
  (vs (vs (vs (vs vz)))))))) (app (var (vs (vs (vs (vs (vs (vs vz))))))) (var vz))) (var (vs vz))))))
  (eq (var (vs (vs vz))) (var vz))))) (var vz) (inst {a = (atom 1)} (all {a = (atom 1)} (all {a = (atom
  1)} (all {a = (atom 1)} (imp (all {a = (atom 0)} (eq (app (app (var (vs (vs (vs (vs (vs (vs vz)))))))
  (var (vs (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))) (app (var (vs
  (vs (vs (vs (vs (vs (vs vz)))))))) (var vz))) (var (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs
  (vs (vs vz))))))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))) (app
  (var (vs (vs (vs (vs (vs (vs (vs vz)))))))) (var vz))) (var (vs vz)))))) (eq (var (vs (vs vz))) (var
  vz)))))) (var (vs (vs (vs (vs (vs (vs vz))))))) (hyp (there here)))))) (gen (transport {a = (atom 1)}
  {x = (app (app (var (vs (vs (vs (vs vz))))) (app (var (vs (vs (vs vz)))) (var vz))) (var (vs vz)))} {y
  = (app (app (var (vs (vs (vs (vs vz))))) (app (var (vs (vs (vs vz)))) (var vz))) (var (vs (vs (vs (vs
  (vs (vs (vs vz)))))))))} (eq (app (app (var (vs (vs (vs vz)))) (var (vs (vs (vs (vs (vs (vs (vs (vs
  vz)))))))))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (app (var (vs (vs (vs (vs vz))))) (var (vs
  vz)))) (var (vs (vs vz))))) (app (app (var (vs (vs (vs vz)))) (var (vs (vs (vs (vs (vs (vs (vs (vs
  vz)))))))))) (var vz))) (transport {a = (atom 1)} {x = (var (vs (vs (vs (vs (vs (vs (vs vz))))))))} {y
  = (app (app (var (vs (vs (vs (vs vz))))) (app (var (vs (vs (vs vz)))) (var vz))) (var (vs (vs (vs (vs
  (vs (vs (vs vz)))))))))} (eq (app (app (var (vs (vs (vs (vs (vs vz)))))) (app (var (vs (vs (vs (vs
  vz))))) (var (vs vz)))) (var (vs (vs vz)))) (var vz)) (transport {a = (atom 1)} {x = (app (app (var
  (vs (vs (vs (vs vz))))) (app (var (vs (vs (vs vz)))) (var vz))) (var (vs (vs (vs (vs (vs (vs (vs
  vz)))))))))} {y = (var (vs (vs (vs (vs (vs (vs (vs vz))))))))} (eq (var vz) (app (app (var (vs (vs (vs
  (vs (vs vz)))))) (app (var (vs (vs (vs (vs vz))))) (var (vs vz)))) (var (vs (vs (vs (vs (vs (vs (vs
  (vs vz))))))))))) (inst {a = (atom 1)} (eq (app (app (var (vs (vs (vs (vs (vs vz)))))) (var vz)) (var
  (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (var (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (app
  (var (vs (vs (vs vz)))) (var vz)) (hyp (there (there (there here))))) same) (inst {a = (atom 0)} (eq
  (app (app (var (vs (vs (vs (vs (vs vz)))))) (app (var (vs (vs (vs (vs vz))))) (var vz))) (var (vs (vs
  vz)))) (var (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (var vz) (hyp here))) same)))))) (gen (gen
  (gen (gen (intro (second {p = (eq (var (vs (vs (vs vz)))) (var (vs vz)))} (mp {p = (all {a = (atom 0)}
  (eq (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs (vs (vs vz)))))) (app (app (var (vs (vs
  (vs (vs (vs (vs (vs vz)))))))) (app (var (vs (vs (vs (vs (vs (vs vz))))))) (var vz))) (var (vs (vs (vs
  vz)))))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs
  (vs (vs (vs (vs vz)))))))) (app (var (vs (vs (vs (vs (vs (vs vz))))))) (var vz))) (var (vs vz))))))}
  (inst {a = (atom 1)} (imp (all {a = (atom 0)} (eq (app (app (var (vs (vs (vs (vs (vs (vs vz)))))))
  (var (vs (vs (vs (vs (vs vz))))))) (app (app (var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))) (app
  (var (vs (vs (vs (vs (vs (vs (vs vz)))))))) (var vz))) (var (vs (vs (vs (vs vz))))))) (app (app (var
  (vs (vs (vs (vs (vs (vs vz))))))) (var (vs (vs (vs vz))))) (app (app (var (vs (vs (vs (vs (vs (vs (vs
  (vs vz))))))))) (app (var (vs (vs (vs (vs (vs (vs (vs vz)))))))) (var vz))) (var (vs vz)))))) (conj
  (eq (var (vs (vs (vs (vs vz))))) (var (vs (vs vz)))) (eq (var (vs (vs (vs vz)))) (var vz)))) (var vz)
  (inst {a = (atom 1)} (all {a = (atom 1)} (imp (all {a = (atom 0)} (eq (app (app (var (vs (vs (vs (vs
  (vs (vs (vs vz)))))))) (var (vs (vs (vs (vs (vs (vs vz)))))))) (app (app (var (vs (vs (vs (vs (vs (vs
  (vs (vs (vs vz)))))))))) (app (var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))) (var vz))) (var (vs (vs
  (vs (vs (vs vz)))))))) (app (app (var (vs (vs (vs (vs (vs (vs (vs vz)))))))) (var (vs (vs vz)))) (app
  (app (var (vs (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (app (var (vs (vs (vs (vs (vs (vs (vs (vs
  vz))))))))) (var vz))) (var (vs vz)))))) (conj (eq (var (vs (vs (vs (vs (vs vz)))))) (var (vs vz)))
  (eq (var (vs (vs (vs (vs vz))))) (var vz))))) (var (vs vz)) (inst {a = (atom 1)} (all {a = (atom 1)}
  (all {a = (atom 1)} (imp (all {a = (atom 0)} (eq (app (app (var (vs (vs (vs (vs (vs (vs (vs (vs
  vz))))))))) (var (vs (vs (vs (vs (vs (vs (vs vz))))))))) (app (app (var (vs (vs (vs (vs (vs (vs (vs
  (vs (vs (vs vz))))))))))) (app (var (vs (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (var vz))) (var
  (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))) (var (vs (vs vz))))
  (app (app (var (vs (vs (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))))) (app (var (vs (vs (vs (vs (vs (vs
  (vs (vs (vs vz)))))))))) (var vz))) (var (vs vz)))))) (conj (eq (var (vs (vs (vs (vs (vs (vs vz)))))))
  (var (vs vz))) (eq (var (vs (vs vz))) (var vz)))))) (var (vs (vs vz))) (inst {a = (atom 1)} (all {a =
  (atom 1)} (all {a = (atom 1)} (all {a = (atom 1)} (imp (all {a = (atom 0)} (eq (app (app (var (vs (vs
  (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (var (vs (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs
  (vs (vs (vs (vs (vs (vs (vs vz)))))))))))) (app (var (vs (vs (vs (vs (vs (vs (vs (vs (vs (vs
  vz))))))))))) (var vz))) (var (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs (vs (vs (vs (vs (vs
  vz)))))))))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs (vs (vs (vs (vs (vs (vs
  vz)))))))))))) (app (var (vs (vs (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))))) (var vz))) (var (vs
  vz)))))) (conj (eq (var (vs (vs (vs vz)))) (var (vs vz))) (eq (var (vs (vs vz))) (var vz))))))) (var
  (vs (vs (vs vz)))) (hyp (there here)))))) (hyp here)))))))))) (second {p = (all {a = (arr (atom 0)
  (atom 1))} (ex {a = (atom 1)} (ex {a = (atom 1)} (all {a = (atom 0)} (eq (app (var (vs (vs (vs vz))))
  (var vz)) (app (app (var (vs (vs (vs (vs vz))))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs (vs
  (vs (vs vz))))))) (app (var (vs (vs (vs (vs (vs vz)))))) (var vz))) (var (vs vz)))))))))} (hyp (there
  (there (there (there (there here))))))))) (gen (transport {a = (atom 1)} {x = (var (vs (vs (vs (vs (vs
  (vs vz)))))))} {y = (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs
  vz))))))))} (eq (var vz) (var (vs (vs (vs (vs (vs (vs (vs vz))))))))) (transport {a = (atom 1)} {x =
  (app (app (var (vs vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))) (app (app (var (vs (vs (vs vz)))) (var
  vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))} {y = (app (app (var (vs (vs (vs vz)))) (var vz)) (var
  (vs (vs (vs (vs (vs (vs vz))))))))} (eq (var (vs (vs (vs (vs (vs (vs (vs vz)))))))) (var vz)) (inst {a
  = (atom 1)} (eq (app (app (var (vs (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs vz))))))))) (var vz))
  (var vz)) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))) (hyp
  (there here))) (transport {a = (atom 1)} {x = (app (app (var (vs vz)) (app (app (var (vs vz)) (app
  (var (vs (vs (vs (vs vz))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs
  vz)))))))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz))))))))))
  (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))} {y = (app (app
  (var (vs vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var
  (vs (vs (vs (vs (vs (vs vz)))))))))} (eq (var (vs (vs (vs (vs (vs (vs (vs vz)))))))) (var vz))
  (transport {a = (atom 1)} {x = (app (app (var (vs vz)) (app (var (vs (vs (vs (vs vz))))) (app (app
  (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))) (app (app (var (vs (vs (vs
  vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))} {y = (var (vs (vs (vs (vs (vs (vs
  vz)))))))} (eq (app (app (var (vs (vs vz))) (app (app (var (vs (vs vz))) (app (var (vs (vs (vs (vs (vs
  vz)))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs
  vz))))))))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs
  vz))))))))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs
  vz)))))))))) (app (app (var (vs (vs vz))) (var vz)) (app (app (var (vs (vs (vs (vs vz))))) (var (vs
  vz))) (var (vs (vs (vs (vs (vs (vs (vs vz))))))))))) (inst {a = (atom 1)} (eq (app (app (var (vs (vs
  vz))) (app (var (vs (vs (vs (vs (vs vz)))))) (var vz))) (var vz)) (var (vs (vs (vs (vs (vs (vs (vs
  vz))))))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))) (hyp
  (there (there here)))) same) (transport {a = (atom 1)} {x = (app (app (var (vs vz)) (app (var (vs (vs
  (vs (vs vz))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz))))))))))
  (app (app (var (vs vz)) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs
  vz))))))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz))))))))))} {y
  = (app (app (var (vs vz)) (app (app (var (vs vz)) (app (var (vs (vs (vs (vs vz))))) (app (app (var (vs
  (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))) (app (app (var (vs (vs (vs vz))))
  (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var
  (vs (vs (vs (vs (vs (vs vz)))))))))} (eq (var (vs (vs (vs (vs (vs (vs (vs vz)))))))) (var vz))
  (transport {a = (atom 1)} {x = (app (app (var (vs vz)) (app (app (var (vs vz)) (app (var (vs (vs (vs
  (vs vz))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))) (app
  (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))) (app (app (var (vs
  (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))} {y = (app (app (var (vs vz)) (app
  (var (vs (vs (vs (vs vz))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs
  vz)))))))))) (app (app (var (vs vz)) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs
  (vs (vs vz))))))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs
  vz))))))))))} (eq (var vz) (app (app (var (vs (vs vz))) (app (app (var (vs (vs vz))) (app (var (vs (vs
  (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var (vs (vs (vs (vs (vs
  (vs (vs vz))))))))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var (vs (vs (vs (vs (vs
  (vs (vs vz))))))))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var (vs (vs (vs (vs (vs
  (vs (vs vz))))))))))) (inst {a = (atom 1)} (eq (app (app (var (vs (vs vz))) (app (app (var (vs (vs
  vz))) (app (var (vs (vs (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz)))
  (var (vs (vs (vs (vs (vs (vs (vs vz))))))))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz)))
  (var (vs (vs (vs (vs (vs (vs (vs vz))))))))))) (var vz)) (app (app (var (vs (vs vz))) (app (var (vs
  (vs (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var (vs (vs (vs (vs
  (vs (vs (vs vz))))))))))) (app (app (var (vs (vs vz))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs
  vz))) (var (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (var vz)))) (app (app (var (vs (vs (vs vz)))) (var
  vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))) (inst {a = (atom 1)} (all {a = (atom 1)} (eq (app (app
  (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs vz)))) (app (var (vs (vs (vs (vs (vs (vs vz)))))))
  (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (var (vs (vs (vs (vs (vs (vs (vs (vs
  vz)))))))))))) (var (vs vz)))) (var vz)) (app (app (var (vs (vs (vs vz)))) (app (var (vs (vs (vs (vs
  (vs (vs vz))))))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (var (vs (vs (vs (vs
  (vs (vs (vs (vs vz)))))))))))) (app (app (var (vs (vs (vs vz)))) (var (vs vz))) (var vz))))) (app (app
  (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))) (inst {a = (atom 1)} (all {a
  = (atom 1)} (all {a = (atom 1)} (eq (app (app (var (vs (vs (vs (vs vz))))) (app (app (var (vs (vs (vs
  (vs vz))))) (var (vs (vs vz)))) (var (vs vz)))) (var vz)) (app (app (var (vs (vs (vs (vs vz))))) (var
  (vs (vs vz)))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var vz)))))) (app (var (vs (vs
  (vs (vs vz))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))
  (hyp (there (there (there here))))))) same) (transport {a = (atom 1)} {x = (app (app (var (vs vz))
  (app (var (vs (vs (vs (vs vz))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs
  (vs vz)))))))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))}
  {y = (app (app (var (vs vz)) (app (var (vs (vs (vs (vs vz))))) (app (app (var (vs (vs (vs vz)))) (var
  vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))) (app (app (var (vs vz)) (app (app (var (vs (vs (vs
  vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz))))))))) (app (app (var (vs (vs (vs vz)))) (var vz))
  (var (vs (vs (vs (vs (vs (vs vz))))))))))} (eq (var (vs (vs (vs (vs (vs (vs (vs vz)))))))) (var vz))
  (transport {a = (atom 1)} {x = (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs
  (vs vz))))))))} {y = (app (app (var (vs vz)) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs
  (vs (vs (vs (vs vz))))))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs
  vz)))))))))} (eq (app (app (var (vs (vs vz))) (app (var (vs (vs (vs (vs (vs vz)))))) (app (app (var
  (vs (vs (vs (vs vz))))) (var (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs vz))))))))))) (app (app (var
  (vs (vs (vs (vs vz))))) (var (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (app (app (var
  (vs (vs vz))) (app (var (vs (vs (vs (vs (vs vz)))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs
  vz))) (var (vs (vs (vs (vs (vs (vs (vs vz))))))))))) (var vz))) (transport {a = (atom 1)} {x = (app
  (app (var (vs (vs (vs vz)))) (var vz)) (app (app (var (vs vz)) (var (vs (vs (vs (vs (vs (vs vz))))))))
  (var (vs (vs (vs (vs (vs (vs vz)))))))))} {y = (app (app (var (vs vz)) (app (app (var (vs (vs (vs
  vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz))))))))) (app (app (var (vs (vs (vs vz)))) (var vz))
  (var (vs (vs (vs (vs (vs (vs vz)))))))))} (eq (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz)))
  (var (vs (vs (vs (vs (vs (vs (vs vz))))))))) (var vz)) (inst {a = (atom 1)} (eq (app (app (var (vs (vs
  (vs (vs vz))))) (var (vs vz))) (app (app (var (vs (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs
  vz))))))))) (var vz))) (app (app (var (vs (vs vz))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs
  vz))) (var (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs
  vz))) (var vz)))) (var (vs (vs (vs (vs (vs (vs vz))))))) (inst {a = (atom 1)} (all {a = (atom 1)} (eq
  (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (app (app (var (vs (vs (vs vz)))) (var
  (vs vz))) (var vz))) (app (app (var (vs (vs (vs vz)))) (app (app (var (vs (vs (vs (vs (vs vz))))))
  (var (vs (vs vz)))) (var (vs vz)))) (app (app (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs vz))))
  (var vz))))) (var (vs (vs (vs (vs (vs (vs vz))))))) (inst {a = (atom 1)} (all {a = (atom 1)} (all {a =
  (atom 1)} (eq (app (app (var (vs (vs (vs (vs (vs (vs vz))))))) (var (vs (vs vz)))) (app (app (var (vs
  (vs (vs (vs vz))))) (var (vs vz))) (var vz))) (app (app (var (vs (vs (vs (vs vz))))) (app (app (var
  (vs (vs (vs (vs (vs (vs vz))))))) (var (vs (vs vz)))) (var (vs vz)))) (app (app (var (vs (vs (vs (vs
  (vs (vs vz))))))) (var (vs (vs vz)))) (var vz)))))) (var vz) (hyp here)))) (transport {a = (atom 1)}
  {x = (var (vs (vs (vs (vs (vs (vs vz)))))))} {y = (app (app (var (vs vz)) (var (vs (vs (vs (vs (vs (vs
  vz)))))))) (var (vs (vs (vs (vs (vs (vs vz))))))))} (eq (app (app (var (vs (vs (vs (vs vz))))) (var
  (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs vz))))))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs
  vz))) (var vz))) (transport {a = (atom 1)} {x = (app (app (var (vs vz)) (var (vs (vs (vs (vs (vs (vs
  vz)))))))) (var (vs (vs (vs (vs (vs (vs vz))))))))} {y = (var (vs (vs (vs (vs (vs (vs vz)))))))} (eq
  (var vz) (app (app (var (vs (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs vz))))))))) (var (vs (vs (vs
  (vs (vs (vs (vs vz)))))))))) (inst {a = (atom 1)} (eq (app (app (var (vs (vs vz))) (var (vs (vs (vs
  (vs (vs (vs (vs vz))))))))) (var vz)) (var vz)) (var (vs (vs (vs (vs (vs (vs vz))))))) (hyp (there
  here))) same) same)) same) (transport {a = (atom 1)} {x = (app (app (var (vs vz)) (app (var (vs (vs
  (vs (vs vz))))) (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz))))))))))
  (app (app (var (vs (vs (vs vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))))} {y = (var (vs
  (vs (vs (vs (vs (vs vz)))))))} (eq (var vz) (app (app (var (vs (vs vz))) (app (var (vs (vs (vs (vs (vs
  vz)))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs
  vz))))))))))) (app (app (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var (vs (vs (vs (vs (vs (vs (vs
  vz))))))))))) (inst {a = (atom 1)} (eq (app (app (var (vs (vs vz))) (app (var (vs (vs (vs (vs (vs
  vz)))))) (var vz))) (var vz)) (var (vs (vs (vs (vs (vs (vs (vs vz))))))))) (app (app (var (vs (vs (vs
  vz)))) (var vz)) (var (vs (vs (vs (vs (vs (vs vz)))))))) (hyp (there (there here)))) same))))) same)))

accepted : Accept bytes laws conclusion
accepted = checked derivation refl

interpreted : (I : Nat → Set) (ρ : Model.Env I Γ) →
  Model.Satisfies I laws ρ → Model.TrueAt I conclusion ρ
interpreted = interpret accepted
