{-# OPTIONS --safe --without-K #-}
module Topos.Local where

open import Topos.Replay
open import Agda.Builtin.Maybe

A : Ty
A = atom 0

cover : Form []
cover = ex {a = A} top

diagonal : Form []
diagonal = ex {a = A} (ex {a = A} (eq (var (vs vz)) (var vz)))

input : Bytes
input = 84 ∷ 80 ∷ 1 ∷ 0 ∷ 1 ∷ 14 ∷ 0 ∷ 0 ∷ 2 ∷ 14 ∷ 0 ∷ 0 ∷ 14 ∷ 0 ∷ 0 ∷
        8 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 14 ∷ 14 ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 13 ∷ 0 ∷ 0 ∷
        13 ∷ 0 ∷ 0 ∷ 15 ∷ []

certificate : Accept small input (cover ∷ []) diagonal
certificate = checked
  (unpack {a = A} {p = top} (hyp here) (witness (var vz) (witness (var vz) same))) refl

-- Equality elimination also works at the type of the classifier.
rewrite-proposition : {Γ : Ctx} (p q : Form Γ) → Proof (eq p q ∷ p ∷ []) q
rewrite-proposition p q =
  transport {a = prop} {x = p} {y = q} (var vz) (hyp here) (hyp (there here))

overlong : stream (wide []) (128 ∷ 0 ∷ []) ≡ nothing
overlong = refl

large : stream (wide []) (255 ∷ 1 ∷ 128 ∷ 2 ∷ []) ≡ just (255 ∷ 256 ∷ [])
large = refl

module Test {o h} (E : Elementary o h) (atoms : Nat → Elementary.Obj E) where
  open Interpret E atoms

  -- The hypothesis supplies an epi, with no section as part of the data.
  inhabit : Epi (bang {atoms 0}) → Holds (denote cover)
  inhabit epi = from (hold-some {X = I} {A = atoms 0} true)
                (local (atoms 0) bang epi id (true-pull _))

  closed : ∀ {m bs} (p : Form []) → Accept m bs (cover ∷ []) p →
           Epi (bang {atoms 0}) → Holds (denote p)
  closed p cert epi = sound (Accept.derivation cert) (taut []) (inhabit epi , empty)

  example : Epi (bang {atoms 0}) → Holds (denote diagonal)
  example = closed diagonal certificate
