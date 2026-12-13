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

def readTy : Nat → Read Ty
  | 0 => failure
  | n + 1 => do
    match ← octet with
    | 0 => return .atom (← octet)
    | 1 => return .one
    | 2 => return .prop
    | 3 => return .prod (← readTy n) (← readTy n)
    | 4 => return .arr (← readTy n) (← readTy n)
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

def readTerm : (n : Nat) → (g : Ctx) → Read (Term g)
  | 0, _ => failure
  | n+1, g => do
    match ← octet with
    | 0 =>
      let some ⟨a, j⟩ := readVar g (← octet) | failure
      return ⟨a, .var j⟩
    | 1 => return ⟨_, .lit .unit⟩
    | 2 => return ⟨_, .lit .top⟩
    | 3 => return ⟨_, .lit .bot⟩
    | 4 =>
      let ⟨.prod _ _, x⟩ ← readTerm n g | failure
      return ⟨_, .un .fst x⟩
    | 5 =>
      let ⟨.prod _ _, x⟩ ← readTerm n g | failure
      return ⟨_, .un .snd x⟩
    | 6 =>
      let ⟨_, x⟩ ← readTerm n g
      let ⟨_, y⟩ ← readTerm n g
      return ⟨_, .bin .pair x y⟩
    | 7 =>
      let ⟨.arr a _, f⟩ ← readTerm n g | failure
      let x ← expect a (← readTerm n g)
      return ⟨_, .bin .app f x⟩
    | 8 =>
      let ⟨a, x⟩ ← readTerm n g
      let y ← expect a (← readTerm n g)
      return ⟨_, .bin .eq x y⟩
    | 9 =>
      let x ← expect .prop (← readTerm n g)
      let y ← expect .prop (← readTerm n g)
      return ⟨_, .bin .conj x y⟩
    | 10 =>
      let x ← expect .prop (← readTerm n g)
      let y ← expect .prop (← readTerm n g)
      return ⟨_, .bin .disj x y⟩
    | 11 =>
      let x ← expect .prop (← readTerm n g)
      let y ← expect .prop (← readTerm n g)
      return ⟨_, .bin .imp x y⟩
    | 12 =>
      let a ← readTy n
      let ⟨_, x⟩ ← readTerm n (a :: g)
      return ⟨_, .bind .lam x⟩
    | 13 =>
      let a ← readTy n
      let x ← expect .prop (← readTerm n (a :: g))
      return ⟨_, .bind .all x⟩
    | 14 =>
      let a ← readTy n
      let x ← expect .prop (← readTerm n (a :: g))
      return ⟨_, .bind .ex x⟩
    | _ => failure

def formula (n : Nat) (g : Ctx) : Read (Form g) := do
  expect .prop (← readTerm n g)

def many (r : Read α) : Nat → Read (List α)
  | 0 => pure []
  | n+1 => do return (← r) :: (← many r n)

structure Statement where
  context : Ctx
  premises : Hyps context
  goal : Form context
  deriving DecidableEq

def header (n : Nat) : Read Statement := do
  if (← octet) != 84 then failure
  if (← octet) != 80 then failure
  if (← octet) != 1 then failure
  let g ← many (readTy n) (← octet)
  let H ← many (formula n g) (← octet)
  let p ← formula n g
  return ⟨g, H, p⟩

end Wire
end ToposProof
