import metatheory.Wide

/-! Scope is part of each example. A large variable is typed in a long
context and a large hypothesis refers to an actual premise. -/
namespace ToposProof.Wire.Wide.Boundary

def context : Nat → Ctx
  | 0 => [.prop]
  | n+1 => .prop :: context n

def lastVar : (n : Nat) → Var (context n) .prop
  | 0 => .z
  | n+1 => .s (lastVar n)

def p (n : Nat) : Form (context n) := .var (lastVar n)

def pad {g : Ctx} (x : Form g) : Nat → Hyps g
  | 0 => [x]
  | k+1 => .lit .top :: pad x k

theorem lastHyp {g : Ctx} (x : Form g) (n : Nat) : lookup (pad x n) n = some x := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

def expected (n : Nat) : Statement := ⟨context n, pad (p n) n, p n⟩
def proof (n : Nat) : Deriv (expected n).premises (expected n).goal :=
  .hyp n (lastHyp _ n)

theorem positions (n : Nat) :
    (expected n).context.length = n + 1 ∧
    (expected n).premises.length = n + 1 ∧
    putTerm (expected n).goal [] = [0,n] ∧ putProof (proof n) [] = [0,n] := by
  have len {g : Ctx} (x : Form g) (k : Nat) : (pad x k).length = k + 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pad, List.length_cons, ih]
  have idx : indexOf (lastVar n) = n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  refine ⟨?_, len _ n, ?_, rfl⟩
  · clear idx
    change (context n).length = n + 1
    induction n with
    | zero => rfl
    | succ n ih => rw [context, List.length_cons, ih]
  · change [0, indexOf (lastVar n)] = [0,n]
    rw [idx]

def atIndex (n : Nat) :=
  decode [] (expected n) (encode [] (expected n) (proof n)) = some (proof n)

theorem arbitrary (n : Nat) : atIndex n := roundTrip _ _ _

theorem bothSides : atIndex 254 ∧ atIndex 255 ∧ atIndex 256 ∧ atIndex 65536 :=
  ⟨arbitrary _, arbitrary _, arbitrary _, arbitrary _⟩

def atomStatement (n : Nat) : Statement :=
  ⟨[.atom n], [], .bin .eq (.var .z) (.var .z)⟩

theorem atomIndex (n : Nat) :
    decode [] (atomStatement n) (encode [] (atomStatement n) .refl) = some .refl :=
  roundTrip _ _ _

def trivial : Statement := ⟨[], [], .lit .top⟩
def sample : Bytes := [84,80,2,0,0,0,2,1]

theorem accepted : accepts [] trivial sample = true := by rfl
theorem overlong : accepts [] trivial [84,80,2,128,0,0,0,2,1] = false := by rfl
theorem partialGroup : accepts [] trivial [84,80,2,0,0,0,2,128] = false := by rfl
theorem badByte : accepts [] trivial [84,80,2,0,0,0,2,257] = false := by rfl
theorem unknownRule : accepts [] trivial [84,80,2,0,0,0,2,23] = false := by rfl
theorem tooFewPremises : accepts [] trivial [84,80,2,0,0,0,2,0,0] = false := by rfl

#print axioms positions
#print axioms bothSides
#print axioms atomIndex
#print axioms accepted
end ToposProof.Wire.Wide.Boundary
