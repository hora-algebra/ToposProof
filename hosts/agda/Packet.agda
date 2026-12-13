{-# OPTIONS --safe --without-K #-}
module Packet where

open import Calculus
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat using (_<_; _==_)
open import Agda.Builtin.Maybe

Bytes = List Nat

data Tree : Set where
  node : Nat → List Tree → Tree

record Raw : Set where
  constructor packet
  field
    context premises : List Tree
    goal proof : Tree

data Kind : Set where index ty tm pf : Kind

-- Exactly one opcode per node. The index grammar has a single literal.
args : Kind → Nat → Maybe (List Kind)
args index _ = just []
args ty 0 = just (index ∷ [])
args ty 1 = just []
args ty 2 = just []
args ty 3 = just (ty ∷ ty ∷ [])
args ty 4 = just (ty ∷ ty ∷ [])
args tm 0 = just (index ∷ [])
args tm 1 = just []
args tm 2 = just []
args tm 3 = just []
args tm 4 = just (tm ∷ [])
args tm 5 = just (tm ∷ [])
args tm 6 = just (tm ∷ tm ∷ [])
args tm 7 = just (tm ∷ tm ∷ [])
args tm 8 = just (tm ∷ tm ∷ [])
args tm 9 = just (tm ∷ tm ∷ [])
args tm 10 = just (tm ∷ tm ∷ [])
args tm 11 = just (tm ∷ tm ∷ [])
args tm 12 = just (ty ∷ tm ∷ [])
args tm 13 = just (ty ∷ tm ∷ [])
args tm 14 = just (ty ∷ tm ∷ [])
args pf 0 = just (index ∷ [])
args pf 1 = just []
args pf 2 = just (pf ∷ [])
args pf 3 = just (pf ∷ [])
args pf 4 = just (tm ∷ pf ∷ pf ∷ [])
args pf 5 = just (pf ∷ pf ∷ [])
args pf 6 = just (tm ∷ pf ∷ [])
args pf 7 = just (tm ∷ pf ∷ [])
args pf 8 = just (pf ∷ [])
args pf 9 = just (pf ∷ [])
args pf 10 = just (tm ∷ pf ∷ pf ∷ pf ∷ [])
args pf 11 = just (pf ∷ [])
args pf 12 = just (tm ∷ tm ∷ pf ∷ [])
args pf 13 = just (tm ∷ pf ∷ [])
args pf 14 = just (tm ∷ pf ∷ pf ∷ [])
args pf 15 = just []
args pf 16 = just (tm ∷ tm ∷ tm ∷ pf ∷ pf ∷ [])
args pf 17 = just []
args pf 18 = just []
args pf 19 = just []
args pf 20 = just []
args pf (suc 20) = just (pf ∷ [])
args pf (suc (suc 20)) = just (pf ∷ pf ∷ [])
args _ _ = nothing

Parser : Set → Set
Parser A = Bytes → Maybe (Σ A (λ _ → Bytes))

pure : ∀ {A} → A → Parser A
pure x bs = just (x , bs)

fail : ∀ {A} → Parser A
fail _ = nothing

infixl 1 _>>=_
_>>=_ : ∀ {A B} → Parser A → (A → Parser B) → Parser B
(p >>= f) bs with p bs
... | nothing = nothing
... | just (x , xs) = f x xs

byte : Parser Nat
byte [] = nothing
byte (x ∷ xs) with x < 256
... | true = just (x , xs)
... | false = nothing

runMany : (Kind → Parser Tree) → Maybe (List Kind) → Parser (List Tree)
runMany parse nothing = fail
runMany parse (just []) = pure []
runMany parse (just (k ∷ ks)) = do
  x ← parse k
  xs ← runMany parse (just ks)
  pure (x ∷ xs)

parse : Nat → Kind → Parser Tree
parse zero k = fail
parse (suc n) k = do
  code ← byte
  children ← runMany (parse n) (args k code)
  pure (node code children)

rep : Nat → Kind → List Kind
rep zero k = []
rep (suc n) k = k ∷ rep n k

length : Bytes → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

read : Nat → Parser Raw
read n = do
  c ← byte
  Γ ← runMany (parse n) (just (rep c ty))
  m ← byte
  H ← runMany (parse n) (just (rep m tm))
  g ← parse n tm
  d ← parse n pf
  pure (packet Γ H g d)

decode : Bytes → Maybe Raw
decode (x ∷ y ∷ 1 ∷ bs) with x == 84 | y == 80 | read (length bs) bs
... | true | true | just (r , []) = just r
... | _ | _ | _ = nothing
decode _ = nothing
