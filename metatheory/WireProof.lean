import metatheory.WireTerms

/-! Replay checks annotations and reconstructs a derivation. Dummy results
or proof holes have no representation in the successful return type. -/
namespace ToposProof.Wire

def target {g : Ctx} {H : Hyps g} {p : Form g} (q : Form g) (d : Deriv H p) :
    Read (Deriv H q) :=
  if h : p = q then pure (h ▸ d) else failure

abbrev ProofReader := ∀ {g : Ctx} (H : Hyps g) (p : Form g), Read (Deriv H p)

/-- Separate the recursion on fuel from the dependent matches on the goal. -/
def proofStep (next : Read Nat) (n : Nat) (recur : ProofReader)
    {g : Ctx} (H : Hyps g) (p : Form g) (tag : Nat) : Read (Deriv H p) := do
    match tag with
    | 0 =>
      let i ← next
      if h : lookup H i = some p then return .hyp i h else failure
    | 1 => target p (.truth (H := H))
    | 2 => return .absurd (← recur H (.lit .bot))
    | 3 =>
      match p with
      | .bin .imp x y => target p (.intro (← recur (x :: H) y))
      | _ => failure
    | 4 =>
      let x ← formulaWith next n g
      return .mp (← recur H (.bin .imp x p)) (← recur H x)
    | 5 =>
      match p with
      | .bin .conj x y => target p (.both (← recur H x) (← recur H y))
      | _ => failure
    | 6 =>
      let y ← formulaWith next n g
      return .first (← recur H (.bin .conj p y))
    | 7 =>
      let x ← formulaWith next n g
      return .second (← recur H (.bin .conj x p))
    | 8 =>
      match p with
      | .bin .disj x y => target p (.left (q := y) (← recur H x))
      | _ => failure
    | 9 =>
      match p with
      | .bin .disj x y => target p (.right (p := x) (← recur H y))
      | _ => failure
    | 10 =>
      let .bin .disj x y ← formulaWith next n g | failure
      return .cases (← recur H (.bin .disj x y))
        (← recur (x :: H) p) (← recur (y :: H) p)
    | 11 =>
      match p with
      | .bind .all x => target p (.gen (← recur (shift _ H) x))
      | _ => failure
    | 12 =>
      let .bind (.all (a := a)) x ← formulaWith next n g | failure
      let t ← expect a (← readTermWith next n g)
      let d ← recur H (.bind .all x)
      target p (.inst t d)
    | 13 =>
      match p with
      | .bind (.ex (a := a)) x =>
        let t ← expect a (← readTermWith next n g)
        target p (.witness (p := x) t (← recur H (sub (single t) x)))
      | _ => failure
    | 14 =>
      let .bind .ex x ← formulaWith next n g | failure
      return .unpack (← recur H (.bind .ex x))
        (← recur (x :: shift _ H) (wk p))
    | 15 =>
      match p with
      | .bin .eq x _ => target p (.refl (x := x))
      | _ => failure
    | 16 =>
      let ⟨a, x⟩ ← readTermWith next n g
      let y ← expect a (← readTermWith next n g)
      let q ← formulaWith next n (a :: g)
      let d ← recur H (.bin .eq x y)
      let e ← recur H (sub (single x) q)
      target p (.rewrite q d e)
    | 17 =>
      match p with
      | .bin .eq (.bin .app (.bind .lam f) t) _ =>
        target p (.beta (H := H) (f := f) (x := t))
      | _ => failure
    | 18 =>
      match p with
      | .bin .eq (.un .fst (.bin .pair x y)) _ =>
        target p (.projL (H := H) (x := x) (y := y))
      | .bin .eq (.un .snd (.bin .pair x y)) _ =>
        target p (.projR (H := H) (x := x) (y := y))
      | _ => failure
    | 19 =>
      match p with
      | .bin (.eq (a := .prod _ _)) _ y =>
        target p (.eta (H := H) (x := y))
      | _ => failure
    | 20 =>
      match p with
      | .bin (.eq (a := .one)) x y => target p (.unique (x := x) (y := y))
      | _ => failure
    | 21 =>
      match p with
      | .bin (.eq (a := .arr _ _)) x y =>
        target p (.ext (f := x) (k := y) (← recur (shift _ H) (.bin .eq (atVar x) (atVar y))))
      | _ => failure
    | 22 =>
      match p with
      | .bin (.eq (a := .prop)) x y =>
        target p (.iff (← recur H (.bin .imp x y)) (← recur H (.bin .imp y x)))
      | _ => failure
    | _ => failure

def readProofWith (next : Read Nat) : Nat → ProofReader
  | 0 => fun _ _ => failure
  | n+1 => fun H p => next >>= proofStep next n (readProofWith next n) H p

abbrev readProof := readProofWith octet

end ToposProof.Wire
