{-# OPTIONS --safe --without-K #-}
module Topos.Replay where

open import Topos.Soundness public
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (_<_; _+_; _-_; _*_)
open import Agda.Builtin.Maybe

-- Replay an independently supplied typed tree against the entire input.
-- All indices and both projections retain their typed scope.
Bytes = List Nat
Writer = Bytes → Bytes

data Mode : Set where
  small : Mode
  wide : Bytes → Mode

octets : Bytes → Bool
octets [] = true
octets (n ∷ ns) with n < 256
... | true = octets ns
... | false = false

read-numbers : Bytes → Maybe Bytes
read-numbers [] = just []
read-numbers (b ∷ bs) with b < 128 | b < 256 | read-numbers bs
... | true  | _    | just xs = just (b ∷ xs)
... | false | true | just (suc k ∷ xs) = just ((b - 128 + 128 * suc k) ∷ xs)
... | _     | _    | _ = nothing

stream : Mode → Bytes → Maybe Bytes
stream small bs with octets bs
... | true = just bs
... | false = nothing
stream (wide _) bs = read-numbers bs

variable-index : ∀ {Γ a} → Var Γ a → Nat
variable-index vz = 0
variable-index (vs i) = suc (variable-index i)

premise-index : ∀ {Γ} {p : Form Γ} {H} → Member p H → Nat
premise-index here = 0
premise-index (there i) = suc (premise-index i)

type-code : Ty → Writer
type-code (atom i) s = 0 ∷ i ∷ s
type-code one s = 1 ∷ s
type-code prop s = 2 ∷ s
type-code (prod a b) s = 3 ∷ type-code a (type-code b s)
type-code (arr a b) s = 4 ∷ type-code a (type-code b s)

term : ∀ {Γ a} → Tm Γ a → Writer
term (var i) s = 0 ∷ variable-index i ∷ s
term unit s = 1 ∷ s
term top s = 2 ∷ s
term bot s = 3 ∷ s
term (proj₁ x) s = 4 ∷ term x s
term (proj₂ x) s = 5 ∷ term x s
term (pairT x y) s = 6 ∷ term x (term y s)
term (appT f x) s = 7 ∷ term f (term x s)
term (eq x y) s = 8 ∷ term x (term y s)
term (conj p q) s = 9 ∷ term p (term q s)
term (disj p q) s = 10 ∷ term p (term q s)
term (imp p q) s = 11 ∷ term p (term q s)
term (lam {a} t) s = 12 ∷ type-code a (term t s)
term (all {a} p) s = 13 ∷ type-code a (term p s)
term (ex {a} p) s = 14 ∷ type-code a (term p s)

proof : ∀ {Γ H p} → Proof {Γ} H p → Writer
proof (hyp i) s = 0 ∷ premise-index i ∷ s
proof truthI s = 1 ∷ s
proof (absurd d) s = 2 ∷ proof d s
proof (intro d) s = 3 ∷ proof d s
proof (applyI {p} d e) s = 4 ∷ term p (proof d (proof e s))
proof (both d e) s = 5 ∷ proof d (proof e s)
proof (first {q = q} d) s = 6 ∷ term q (proof d s)
proof (second {p} d) s = 7 ∷ term p (proof d s)
proof (leftI d) s = 8 ∷ proof d s
proof (rightI d) s = 9 ∷ proof d s
proof (cases {p} {q} d l r) s = 10 ∷ term (disj p q) (proof d (proof l (proof r s)))
proof (gen d) s = 11 ∷ proof d s
proof (inst p x d) s = 12 ∷ term (all p) (term x (proof d s))
proof (witness x d) s = 13 ∷ term x (proof d s)
proof (unpack {p = p} d e) s = 14 ∷ term (ex p) (proof d (proof e s))
proof same s = 15 ∷ s
proof (transport {x = x} {y} p d e) s = 16 ∷ term x (term y (term p (proof d (proof e s))))
proof beta s = 17 ∷ s
proof projL s = 18 ∷ s
proof projR s = 18 ∷ s
proof productEta s = 19 ∷ s
proof uniqueI s = 20 ∷ s
proof (ext d) s = 21 ∷ proof d s
proof (equiv d e) s = 22 ∷ proof d (proof e s)

len : ∀ {A : Set} → List A → Nat
len [] = 0
len (_ ∷ xs) = suc (len xs)

put : ∀ {A : Set} → (A → Writer) → List A → Writer
put f [] s = s
put f (x ∷ xs) s = f x (put f xs s)

many : ∀ {A : Set} → (A → Writer) → List A → Writer
many f xs s = len xs ∷ put f xs s

frame : Mode → Writer
frame small s = 84 ∷ 80 ∷ 1 ∷ s
frame (wide key) s = 84 ∷ 80 ∷ 2 ∷ many _∷_ key s

erase : ∀ {Γ H p} → Mode → Proof {Γ} H p → Bytes
erase {Γ} {H} {p} m d = frame m (many type-code Γ (many term H (term p (proof d []))))

record Accept (m : Mode) (bytes : Bytes) {Γ : Ctx} (H : List (Form Γ)) (p : Form Γ) : Set where
  constructor checked
  field
    derivation : Proof H p
    matches : stream m bytes ≡ just (erase m derivation)

module Interpret {o h} (E : Elementary o h) (atoms : Nat → Elementary.Obj E) where
  open Soundness E atoms public
  private variable
    Γ : Ctx
    H : List (Form Γ)
    p : Form Γ
    m : Mode
    bytes : Bytes

  valid : Accept m bytes {Γ} H p → Included (premises H) (denote p)
  valid cert = inclusion (Accept.derivation cert)

  interpreted : Accept m bytes {Γ} H p → (F : TheoryModel H) → Holds (val p (operations F))
  interpreted cert = interpret (Accept.derivation cert)
