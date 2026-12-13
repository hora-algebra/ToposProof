import metatheory.WireTerms

/-! Replay checks annotations and reconstructs a derivation. Dummy results
or proof holes have no representation in the successful return type. -/
namespace ToposProof.Wire

def target {g : Ctx} {H : Hyps g} {p : Form g} (q : Form g) (d : Deriv H p) :
    Read (Deriv H q) :=
  if h : p = q then pure (h ▸ d) else failure

/-- Keep nested conversion patterns out of the recursive equations. -/
def readBeta {g : Ctx} (H : Hyps g) (p : Form g) : Read (Deriv H p) :=
  match (motive := Form g → Read (Deriv H p)) p with
  | .bin .eq (.bin .app (.bind .lam f) t) _ =>
    target p (.beta (H := H) (f := f) (x := t))
  | _ => failure

def readProj {g : Ctx} (H : Hyps g) (p : Form g) : Read (Deriv H p) :=
  match (motive := Form g → Read (Deriv H p)) p with
  | .bin .eq (.un .fst (.bin .pair x y)) _ =>
    target p (.projL (H := H) (x := x) (y := y))
  | .bin .eq (.un .snd (.bin .pair x y)) _ =>
    target p (.projR (H := H) (x := x) (y := y))
  | _ => failure

def readProofWith (next : Read Nat) : Nat → {g : Ctx} → (H : Hyps g) → (p : Form g) → Read (Deriv H p)
  | 0, _, _, _ => failure
  | n+1, g, H, p => do
    match ← next with
    | 0 =>
      let i ← next
      if h : lookup H i = some p then return .hyp i h else failure
    | 1 => target p (.truth (H := H))
    | 2 => return .absurd (← readProofWith next n H (.lit .bot))
    | 3 =>
      match p with
      | .bin .imp x y => target p (.intro (← readProofWith next n (x :: H) y))
      | _ => failure
    | 4 =>
      let x ← formulaWith next n g
      return .mp (← readProofWith next n H (.bin .imp x p)) (← readProofWith next n H x)
    | 5 =>
      match p with
      | .bin .conj x y => target p (.both (← readProofWith next n H x) (← readProofWith next n H y))
      | _ => failure
    | 6 =>
      let y ← formulaWith next n g
      return .first (← readProofWith next n H (.bin .conj p y))
    | 7 =>
      let x ← formulaWith next n g
      return .second (← readProofWith next n H (.bin .conj x p))
    | 8 =>
      match p with
      | .bin .disj x y => target p (.left (q := y) (← readProofWith next n H x))
      | _ => failure
    | 9 =>
      match p with
      | .bin .disj x y => target p (.right (p := x) (← readProofWith next n H y))
      | _ => failure
    | 10 =>
      let .bin .disj x y ← formulaWith next n g | failure
      return .cases (← readProofWith next n H (.bin .disj x y))
        (← readProofWith next n (x :: H) p) (← readProofWith next n (y :: H) p)
    | 11 =>
      match p with
      | .bind .all x => target p (.gen (← readProofWith next n (shift _ H) x))
      | _ => failure
    | 12 =>
      let .bind (.all (a := a)) x ← formulaWith next n g | failure
      let t ← expect a (← readTermWith next n g)
      let d ← readProofWith next n H (.bind .all x)
      target p (.inst t d)
    | 13 =>
      match p with
      | .bind (.ex (a := a)) x =>
        let t ← expect a (← readTermWith next n g)
        target p (.witness (p := x) t (← readProofWith next n H (sub (single t) x)))
      | _ => failure
    | 14 =>
      let .bind .ex x ← formulaWith next n g | failure
      return .unpack (← readProofWith next n H (.bind .ex x))
        (← readProofWith next n (x :: shift _ H) (wk p))
    | 15 =>
      match p with
      | .bin .eq x _ => target p (.refl (x := x))
      | _ => failure
    | 16 =>
      let ⟨a, x⟩ ← readTermWith next n g
      let y ← expect a (← readTermWith next n g)
      let q ← formulaWith next n (a :: g)
      let d ← readProofWith next n H (.bin .eq x y)
      let e ← readProofWith next n H (sub (single x) q)
      target p (.rewrite q d e)
    | 17 => readBeta H p
    | 18 => readProj H p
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
        target p (.ext (f := x) (k := y) (← readProofWith next n (shift _ H) (.bin .eq (atVar x) (atVar y))))
      | _ => failure
    | 22 =>
      match p with
      | .bin (.eq (a := .prop)) x y =>
        target p (.iff (← readProofWith next n H (.bin .imp x y)) (← readProofWith next n H (.bin .imp y x)))
      | _ => failure
    | _ => failure

abbrev readProof := readProofWith octet

end ToposProof.Wire
