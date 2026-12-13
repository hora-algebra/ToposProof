import metatheory.Substitution

/-! Typed derivations of the 23 rules in the pure checker. -/
namespace ToposProof

abbrev Form (g : Ctx) := Tm g .prop
abbrev Hyps (g : Ctx) := List (Form g)
def lookup {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: l, n + 1 => lookup l n

def shift (a : Ty) {g : Ctx} (H : Hyps g) : Hyps (a :: g) := H.map wk
def atVar {g : Ctx} {a b : Ty} (f : Tm g (.arr a b)) : Tm (a :: g) b :=
  .bin .app (wk f) (.var .z)

/-- Type indices record the context, the local premises and the conclusion.
Only hyp can import a premise, and its position must be valid. -/
inductive Deriv : {g : Ctx} → Hyps g → Form g → Type where
  | hyp {g} {H : Hyps g} {p} (n : Nat) : lookup H n = some p → Deriv H p
  | truth {g} {H : Hyps g} : Deriv H (.lit .top)
  | absurd {g} {H : Hyps g} {p} : Deriv H (.lit .bot) → Deriv H p
  | intro {g} {H : Hyps g} {p q} : Deriv (p :: H) q → Deriv H (.bin .imp p q)
  | mp {g} {H : Hyps g} {p q} : Deriv H (.bin .imp p q) → Deriv H p → Deriv H q
  | both {g} {H : Hyps g} {p q} : Deriv H p → Deriv H q → Deriv H (.bin .conj p q)
  | first {g} {H : Hyps g} {p q} : Deriv H (.bin .conj p q) → Deriv H p
  | second {g} {H : Hyps g} {p q} : Deriv H (.bin .conj p q) → Deriv H q
  | left {g} {H : Hyps g} {p q} : Deriv H p → Deriv H (.bin .disj p q)
  | right {g} {H : Hyps g} {p q} : Deriv H q → Deriv H (.bin .disj p q)
  | cases {g} {H : Hyps g} {p q r} :
      Deriv H (.bin .disj p q) → Deriv (p :: H) r → Deriv (q :: H) r → Deriv H r
  | gen {g} {H : Hyps g} {a} {p : Form (a :: g)} :
      Deriv (shift a H) p → Deriv H (.bind .all p)
  | inst {g} {H : Hyps g} {a} {p : Form (a :: g)} (x : Tm g a) :
      Deriv H (.bind .all p) → Deriv H (sub (single x) p)
  | witness {g} {H : Hyps g} {a} {p : Form (a :: g)} (x : Tm g a) :
      Deriv H (sub (single x) p) → Deriv H (.bind .ex p)
  | unpack {g} {H : Hyps g} {a} {p : Form (a :: g)} {q} :
      Deriv H (.bind .ex p) → Deriv (p :: shift a H) (wk q) → Deriv H q
  | refl {g} {H : Hyps g} {a} {x : Tm g a} : Deriv H (.bin .eq x x)
  | rewrite {g} {H : Hyps g} {a} {x y : Tm g a} (p : Form (a :: g)) :
      Deriv H (.bin .eq x y) → Deriv H (sub (single x) p) → Deriv H (sub (single y) p)
  | beta {g} {H : Hyps g} {a b} {f : Tm (a :: g) b} {x : Tm g a} :
      Deriv H (.bin .eq (.bin .app (.bind .lam f) x) (sub (single x) f))
  | projL {g} {H : Hyps g} {a b} {x : Tm g a} {y : Tm g b} :
      Deriv H (.bin .eq (.un .fst (.bin .pair x y)) x)
  | projR {g} {H : Hyps g} {a b} {x : Tm g a} {y : Tm g b} :
      Deriv H (.bin .eq (.un .snd (.bin .pair x y)) y)
  | eta {g} {H : Hyps g} {a b} {x : Tm g (.prod a b)} :
      Deriv H (.bin .eq (.bin .pair (.un .fst x) (.un .snd x)) x)
  | unique {g} {H : Hyps g} {x y : Tm g .one} : Deriv H (.bin .eq x y)
  | ext {g} {H : Hyps g} {a b} {f k : Tm g (.arr a b)} :
      Deriv (shift a H) (.bin .eq (atVar f) (atVar k)) → Deriv H (.bin .eq f k)
  | iff {g} {H : Hyps g} {p q} :
      Deriv H (.bin .imp p q) → Deriv H (.bin .imp q p) → Deriv H (.bin .eq p q)

end ToposProof
