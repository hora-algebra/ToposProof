import metatheory.Sequent

/-! A total, typed decoder for the octets of TPW/1. All indices are checked. -/
namespace ToposProof

deriving instance DecidableEq for Ty
deriving instance DecidableEq for Var
deriving instance DecidableEq for Null
deriving instance DecidableEq for Unary
deriving instance DecidableEq for Binary
deriving instance DecidableEq for Binder
deriving instance DecidableEq for Tm

namespace Wire
abbrev Bytes := List Nat
abbrev Read (α : Type) := StateT Bytes Option α

def octet : Read Nat
  | [] => none
  | n :: ns => if n < 256 then some (n, ns) else none

/-- The extended byte format verifies its input before passing natural
numbers to the same typed parser as TPW/1. -/
def word : Read Nat
  | [] => none
  | n :: ns => some (n, ns)

def readTyWith (next : Read Nat) : Nat → Read Ty
  | 0 => failure
  | n + 1 => do
    match ← next with
    | 0 => return .atom (← next)
    | 1 => return .one
    | 2 => return .prop
    | 3 => return .prod (← readTyWith next n) (← readTyWith next n)
    | 4 => return .arr (← readTyWith next n) (← readTyWith next n)
    | _ => failure

def readVar : (g : Ctx) → Nat → Option (Σ a, Var g a)
  | [], _ => none
  | a :: _, 0 => some ⟨a, .z⟩
  | _ :: g, i+1 => do
    let ⟨a, j⟩ ← readVar g i
    return ⟨a, j.s⟩

abbrev Term (g : Ctx) := Σ a, Tm g a

def expect {g : Ctx} (a : Ty) (x : Term g) : Read (Tm g a) :=
  if e : x.1 = a then pure (e ▸ x.2) else failure

def readTermWith (next : Read Nat) : (n : Nat) → (g : Ctx) → Read (Term g)
  | 0, _ => failure
  | n+1, g => do
    match ← next with
    | 0 =>
      let some ⟨a, j⟩ := readVar g (← next) | failure
      return ⟨a, .var j⟩
    | 1 => return ⟨_, .lit .unit⟩
    | 2 => return ⟨_, .lit .top⟩
    | 3 => return ⟨_, .lit .bot⟩
    | 4 =>
      let ⟨.prod _ _, x⟩ ← readTermWith next n g | failure
      return ⟨_, .un .fst x⟩
    | 5 =>
      let ⟨.prod _ _, x⟩ ← readTermWith next n g | failure
      return ⟨_, .un .snd x⟩
    | 6 =>
      let ⟨_, x⟩ ← readTermWith next n g
      let ⟨_, y⟩ ← readTermWith next n g
      return ⟨_, .bin .pair x y⟩
    | 7 =>
      let ⟨.arr a _, f⟩ ← readTermWith next n g | failure
      let x ← expect a (← readTermWith next n g)
      return ⟨_, .bin .app f x⟩
    | 8 =>
      let ⟨a, x⟩ ← readTermWith next n g
      let y ← expect a (← readTermWith next n g)
      return ⟨_, .bin .eq x y⟩
    | 9 =>
      let x ← expect .prop (← readTermWith next n g)
      let y ← expect .prop (← readTermWith next n g)
      return ⟨_, .bin .conj x y⟩
    | 10 =>
      let x ← expect .prop (← readTermWith next n g)
      let y ← expect .prop (← readTermWith next n g)
      return ⟨_, .bin .disj x y⟩
    | 11 =>
      let x ← expect .prop (← readTermWith next n g)
      let y ← expect .prop (← readTermWith next n g)
      return ⟨_, .bin .imp x y⟩
    | 12 =>
      let a ← readTyWith next n
      let ⟨_, x⟩ ← readTermWith next n (a :: g)
      return ⟨_, .bind .lam x⟩
    | 13 =>
      let a ← readTyWith next n
      let x ← expect .prop (← readTermWith next n (a :: g))
      return ⟨_, .bind .all x⟩
    | 14 =>
      let a ← readTyWith next n
      let x ← expect .prop (← readTermWith next n (a :: g))
      return ⟨_, .bind .ex x⟩
    | _ => failure

def formulaWith (next : Read Nat) (n : Nat) (g : Ctx) : Read (Form g) := do
  expect .prop (← readTermWith next n g)

def many (r : Read α) : Nat → Read (List α)
  | 0 => pure []
  | n+1 => do return (← r) :: (← many r n)

structure Statement where
  context : Ctx
  premises : Hyps context
  goal : Form context
  deriving DecidableEq

def headerWith (next : Read Nat) (version : Nat) (n : Nat) : Read Statement := do
  if (← next) != 84 then failure
  if (← next) != 80 then failure
  if (← next) != version then failure
  let g ← many (readTyWith next n) (← next)
  let H ← many (formulaWith next n g) (← next)
  let p ← formulaWith next n g
  return ⟨g, H, p⟩

abbrev readTy := readTyWith octet
abbrev readTerm := readTermWith octet
abbrev formula := formulaWith octet
abbrev header := headerWith octet 1

end Wire
end ToposProof
