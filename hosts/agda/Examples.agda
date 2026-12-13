{-# OPTIONS --safe --without-K #-}
module Examples where

open import Calculus
open import Semantics
open import Packet
open import Replay
open import Agda.Builtin.Maybe
open import Agda.Builtin.Bool
import WireImage
import WireKL

action : (X : Set) → (X → X) → Model.Env (λ _ → X) WireImage.Γ
action X e vz = e
action X e (vs ())

-- The input is precisely an endomorphism with its idempotence proof.
image-fixed : (X : Set) (e : X → X) → ((x : X) → e (e x) ≡ e x) →
              (y : X) → Σ X (λ x → e x ≡ y) ⇔ (e y ≡ y)
image-fixed X e idem = WireImage.interpreted (λ _ → X) (action X e) (idem , tt)

module KL (D R : Set) (add : R → R → R) (inc : D → R) (mul : R → R → R)
          (neg : R → R) (I O : R) where
  types : Nat → Set
  types zero = D
  types (suc _) = R

  ops : Model.Env types WireKL.Γ
  ops vz = add
  ops (vs vz) = inc
  ops (vs (vs vz)) = mul
  ops (vs (vs (vs vz))) = neg
  ops (vs (vs (vs (vs vz)))) = I
  ops (vs (vs (vs (vs (vs vz))))) = O
  ops (vs (vs (vs (vs (vs (vs ()))))))

  -- The five premises are still explicit obligations on a model.
  cancel : Model.Satisfies types WireKL.laws ops →
           (b : R) → ((d : D) → mul (inc d) b ≡ O) → b ≡ O
  cancel = WireKL.interpreted types ops

-- Negative cases. In particular, the axiom cannot be dropped even when
-- the input operation is well typed.
flip : Bool → Bool
flip true = false
flip false = true

absurdBool : false ≡ true → Empty
absurdBool ()

no-flip-model : Model.Satisfies (λ _ → Bool) WireImage.laws (action Bool flip) → Empty
no-flip-model h = absurdBool (fst h false)

no-proof-without-law : Proof [] WireImage.conclusion → Empty
no-proof-without-law d =
  let theorem = Model.sound (λ _ → Bool) d (action Bool flip) tt
  in absurdBool (to (theorem true) (false , refl))

bad-opcode : decode (84 ∷ 80 ∷ 1 ∷ 0 ∷ 0 ∷ 2 ∷ 255 ∷ []) ≡ nothing
bad-opcode = refl

truncated : decode (84 ∷ 80 ∷ 1 ∷ 0 ∷ 0 ∷ 2 ∷ []) ≡ nothing
truncated = refl

trailing : decode (84 ∷ 80 ∷ 1 ∷ 0 ∷ 0 ∷ 2 ∷ 1 ∷ 0 ∷ []) ≡ nothing
trailing = refl

wrong-version : decode (84 ∷ 80 ∷ 2 ∷ 0 ∷ 0 ∷ 2 ∷ 1 ∷ []) ≡ nothing
wrong-version = refl

wrong-rule : decode (84 ∷ 80 ∷ 1 ∷ 0 ∷ 0 ∷ 2 ∷ 15 ∷ []) ≡
             just (erase (truth {Γ = []} {H = []})) → Empty
wrong-rule ()
