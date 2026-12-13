import representation.Linear
import representation.Signature

/-! An interpretation of the entire ToposProof signature, including
the field disjunction and all operations unused by the small packet. -/
namespace ToposProof.Representations
open Presheaf Base Model VectorSyntax
noncomputable section

variable {K : Type} [Field K] {C : Small.{0}}

structure Operations (K : Type) [Field K] (C : Small.{0}) where
  space : Presheaf C
  zero : Map (const C PUnit) space
  plus : Map (prod space space) space
  minus : Map (prod space space) space
  neg : Map space space
  smul : Map (prod (const C K) space) space

def Linear.symbols (A : Linear K C) : Operations K C :=
  ⟨A.space, A.zero, A.plus, A.minus, A.negative, A.smul⟩

def point (C : Small.{0}) {K : Type} (k : K) : Map (const C PUnit) (const C K) :=
  ⟨fun _ => k, fun _ _ => rfl⟩

def binaryMap (C : Small.{0}) {K : Type} (f : K → K → K) :
    Map (prod (const C K) (const C K)) (const C K) :=
  ⟨fun p => f p.1 p.2, fun _ _ => rfl⟩

def negMap (C : Small.{0}) (K : Type) [Field K] : Map (const C K) (const C K) :=
  ⟨fun x => -(show K from x), fun _ _ => rfl⟩

def named {X Y : Presheaf C} (f : Map X Y) : Map (const C PUnit) (expo X Y) :=
  transpose (A := const C PUnit) (B := X) (D := Y) ⟨fun p => f.app p.2, fun u x => f.natural u x.2⟩

def named₂ {X Y Z : Presheaf C} (f : Map (prod X Y) Z) :
    Map (const C PUnit) (expo X (expo Y Z)) := named (transpose f)

namespace Operations
variable (A : Operations K C)

abbrev model : Model (category C) := ⟨fun n => if n = 0 then const C K else A.space⟩
abbrev r := Ty.atom 0
abbrev v := Ty.atom 1
abbrev op (a b c : Ty) := Ty.arr a (.arr b c)

def ops : A.model.Env ctx (category C).one :=
  (A.model.taut []).cons (a := r) (point C (0 : K))
  |>.cons (a := v) A.zero
  |>.cons (a := .arr v v) (named A.neg)
  |>.cons (a := op r v v) (named₂ A.smul)
  |>.cons (a := op v v v) (named₂ A.plus)
  |>.cons (a := r) (point C (1 : K))
  |>.cons (a := .arr r r) (named (negMap C K))
  |>.cons (a := op r r r) (named₂ (binaryMap C (· * · : K → K → K)))
  |>.cons (a := op v v v) (named₂ A.minus)
  |>.cons (a := op r r r) (named₂ (binaryMap C (· + · : K → K → K)))

abbrev Law (p : Form ctx) := Holds (eval p A.ops)

theorem add_assoc_valid : A.Law law_add_assoc := by
  unfold Law law_add_assoc
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Map.ext
  rintro i ⟨⟨⟨_, a⟩, b⟩, c⟩
  change K at a b c
  exact add_assoc a b c

theorem add_comm_valid : A.Law law_add_comm := by
  unfold Law law_add_comm
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Map.ext
  rintro i ⟨⟨_, a⟩, b⟩
  change K at a b
  exact add_comm a b

theorem add_zero_valid : A.Law law_add_zero := by
  unfold Law law_add_zero
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Map.ext
  rintro i ⟨_, a⟩
  change K at a
  exact zero_add a

theorem add_neg_valid : A.Law law_add_neg := by
  unfold Law law_add_neg
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Map.ext
  rintro i ⟨_, a⟩
  change K at a
  exact neg_add_cancel a

theorem dist_valid : A.Law law_dist := by
  unfold Law law_dist
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Map.ext
  rintro i ⟨⟨⟨_, a⟩, b⟩, c⟩
  change K at a b c
  exact mul_add a b c

theorem mul_one_valid : A.Law law_mul_one := by
  unfold Law law_mul_one
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Map.ext
  rintro i ⟨_, a⟩
  change K at a
  exact one_mul a

theorem mul_comm_valid : A.Law law_mul_comm := by
  unfold Law law_mul_comm
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Map.ext
  rintro i ⟨⟨_, a⟩, b⟩
  change K at a b
  exact mul_comm a b

theorem mul_assoc_valid : A.Law law_mul_assoc := by
  unfold Law law_mul_assoc
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Map.ext
  rintro i ⟨⟨⟨_, a⟩, b⟩, c⟩
  change K at a b c
  exact mul_assoc a b c

theorem nontrivial_valid : A.Law law_nontrivial := by
  apply imp_at.mpr
  intro U s h
  have hz := (hold_equal _ _).mp h
  apply (holds_iff _).mpr
  intro i u
  exact False.elim (zero_ne_one (α := K) (congrArg (fun f => f.app (i := i) u) hz))

theorem on_elements {M : Model (category C)} {g : Ctx} {p : Form g}
    {U : Presheaf C} {ρ : M.Env g U}
    (h : ∀ i (x : U.obj i), Holds (eval p (ρ.pull (element x)))) :
    Holds (eval p ρ) := by
  apply (holds_iff _).mpr
  intro i x
  have h' := h i x
  rw [← reindex] at h'
  exact (element_holds _ x).mp h'

theorem field_valid : A.Law law_field := by
  apply all_at.mpr
  intro U s x
  apply on_elements
  intro i u
  rw [eval, interpBinary]
  let a : K := x.app u
  by_cases h : a = 0
  · apply join_left
    apply (hold_equal _ _).mpr
    apply Map.ext
    intro j f
    exact (x.natural f u).trans h
  · apply join_right
    let r : Map (rep i) (const C K) := ⟨fun _ => (show K from a⁻¹), fun _ _ => rfl⟩
    apply exists_here r
    apply (hold_equal _ _).mpr
    apply Map.ext
    intro j f
    exact (congrArg (fun z : K => z * a⁻¹) (x.natural f u)).trans (mul_inv_cancel₀ h)

variable {i : C.Obj}

-- Explicit operations in one fibre of the proposed interpretation.
def z (i : C.Obj) : A.space.obj i := A.zero.app PUnit.unit
def add (x y : A.space.obj i) := A.plus.app (x, y)
def sub (x y : A.space.obj i) := A.minus.app (x, y)
def negation (x : A.space.obj i) := A.neg.app x
def scale (a : K) (x : A.space.obj i) := A.smul.app (a, x)

-- In the exponential the first argument is restricted a second time,
-- here along the identity. These definitions record that computation.
def evAdd (x y : A.space.obj i) := A.add (A.space.res (C.id i) x) y
def evSub (x y : A.space.obj i) := A.sub (A.space.res (C.id i) x) y

theorem v_zero_iff :
    A.Law law_v_zero ↔ ∀ i (x : A.space.obj i), A.add (A.z i) x = x := by
  unfold Law law_v_zero
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  constructor
  · intro h i x
    have e := congrArg (fun f => f.app (i := i) (PUnit.unit, x)) h
    change A.evAdd (A.z i) x = x at e
    simpa only [evAdd, identity] using e
  · intro h
    apply Map.ext
    rintro i ⟨_, x⟩
    change A.space.obj i at x
    change A.evAdd (A.z i) x = x
    simpa only [evAdd, identity] using h i x

theorem v_neg_iff :
    A.Law law_v_neg ↔ ∀ i (x : A.space.obj i), A.add (A.negation x) x = A.z i := by
  unfold Law law_v_neg
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  constructor
  · intro h i x
    have e := congrArg (fun f => f.app (i := i) (PUnit.unit, x)) h
    change A.evAdd (A.negation x) x = A.z i at e
    simpa only [evAdd, identity] using e
  · intro h
    apply Map.ext
    rintro i ⟨_, x⟩
    change A.space.obj i at x
    change A.evAdd (A.negation x) x = A.z i
    simpa only [evAdd, identity] using h i x

theorem v_assoc_iff :
    A.Law law_v_assoc ↔ ∀ i (x : A.space.obj i) (y : A.space.obj i) (z : A.space.obj i), A.add (A.add x y) z = A.add x (A.add y z) := by
  unfold Law law_v_assoc
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  constructor
  · intro h i x y z
    have e := congrArg (fun f => f.app (i := i) (((PUnit.unit, x), y), z)) h
    change A.evAdd (A.evAdd x y) z = A.evAdd x (A.evAdd y z) at e
    simpa only [evAdd, identity] using e
  · intro h
    apply Map.ext
    rintro i ⟨⟨⟨_, x⟩, y⟩, z⟩
    change A.space.obj i at x
    change A.space.obj i at y
    change A.space.obj i at z
    change A.evAdd (A.evAdd x y) z = A.evAdd x (A.evAdd y z)
    simpa only [evAdd, identity] using h i x y z

theorem v_comm_iff :
    A.Law law_v_comm ↔ ∀ i (x : A.space.obj i) (y : A.space.obj i), A.add x y = A.add y x := by
  unfold Law law_v_comm
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  constructor
  · intro h i x y
    have e := congrArg (fun f => f.app (i := i) ((PUnit.unit, x), y)) h
    change A.evAdd x y = A.evAdd y x at e
    simpa only [evAdd, identity] using e
  · intro h
    apply Map.ext
    rintro i ⟨⟨_, x⟩, y⟩
    change A.space.obj i at x
    change A.space.obj i at y
    change A.evAdd x y = A.evAdd y x
    simpa only [evAdd, identity] using h i x y

theorem v_sub_iff :
    A.Law law_v_sub ↔ ∀ i (x : A.space.obj i) (y : A.space.obj i), A.sub x y = A.add x (A.negation y) := by
  unfold Law law_v_sub
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  constructor
  · intro h i x y
    have e := congrArg (fun f => f.app (i := i) ((PUnit.unit, x), y)) h
    change A.evSub x y = A.evAdd x (A.negation y) at e
    simpa only [evAdd, evSub, identity] using e
  · intro h
    apply Map.ext
    rintro i ⟨⟨_, x⟩, y⟩
    change A.space.obj i at x
    change A.space.obj i at y
    change A.evSub x y = A.evAdd x (A.negation y)
    simpa only [evAdd, evSub, identity] using h i x y

theorem unit_iff :
    A.Law law_unit ↔ ∀ i (x : A.space.obj i), A.scale 1 x = x := by
  unfold Law law_unit
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  constructor
  · intro h i x
    have e := congrArg (fun f => f.app (i := i) (PUnit.unit, x)) h
    change A.scale 1 x = x at e
    exact e
  · intro h
    apply Map.ext
    rintro i ⟨_, x⟩
    change A.space.obj i at x
    change A.scale 1 x = x
    exact h i x

theorem action_iff :
    A.Law law_action ↔ ∀ i (a : K) (b : K) (x : A.space.obj i), A.scale (a * b) x = A.scale a (A.scale b x) := by
  unfold Law law_action
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  constructor
  · intro h i a b x
    have e := congrArg (fun f => f.app (i := i) (((PUnit.unit, a), b), x)) h
    change A.scale (a * b) x = A.scale a (A.scale b x) at e
    exact e
  · intro h
    apply Map.ext
    rintro i ⟨⟨⟨_, a⟩, b⟩, x⟩
    change K at a
    change K at b
    change A.space.obj i at x
    change A.scale (a * b) x = A.scale a (A.scale b x)
    exact h i a b x

theorem sum_scale_iff :
    A.Law law_sum_scale ↔ ∀ i (a : K) (b : K) (x : A.space.obj i), A.scale (a + b) x = A.add (A.scale a x) (A.scale b x) := by
  unfold Law law_sum_scale
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  constructor
  · intro h i a b x
    have e := congrArg (fun f => f.app (i := i) (((PUnit.unit, a), b), x)) h
    change A.scale (a + b) x = A.evAdd (A.scale a x) (A.scale b x) at e
    simpa only [evAdd, identity] using e
  · intro h
    apply Map.ext
    rintro i ⟨⟨⟨_, a⟩, b⟩, x⟩
    change K at a
    change K at b
    change A.space.obj i at x
    change A.scale (a + b) x = A.evAdd (A.scale a x) (A.scale b x)
    simpa only [evAdd, identity] using h i a b x

theorem scale_sum_iff :
    A.Law law_scale_sum ↔ ∀ i (a : K) (x : A.space.obj i) (y : A.space.obj i), A.scale a (A.add x y) = A.add (A.scale a x) (A.scale a y) := by
  unfold Law law_scale_sum
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  constructor
  · intro h i a x y
    have e := congrArg (fun f => f.app (i := i) (((PUnit.unit, a), x), y)) h
    change A.scale a (A.evAdd x y) = A.evAdd (A.scale a x) (A.scale a y) at e
    simpa only [evAdd, identity] using e
  · intro h
    apply Map.ext
    rintro i ⟨⟨⟨_, a⟩, x⟩, y⟩
    change K at a
    change A.space.obj i at x
    change A.space.obj i at y
    change A.scale a (A.evAdd x y) = A.evAdd (A.scale a x) (A.scale a y)
    simpa only [evAdd, identity] using h i a x y

structure ModuleLaws : Prop where
  v_zero : ∀ i (x : A.space.obj i), A.add (A.z i) x = x
  v_neg : ∀ i (x : A.space.obj i), A.add (A.negation x) x = A.z i
  v_assoc : ∀ i (x : A.space.obj i) (y : A.space.obj i) (z : A.space.obj i), A.add (A.add x y) z = A.add x (A.add y z)
  v_comm : ∀ i (x : A.space.obj i) (y : A.space.obj i), A.add x y = A.add y x
  v_sub : ∀ i (x : A.space.obj i) (y : A.space.obj i), A.sub x y = A.add x (A.negation y)
  unit : ∀ i (x : A.space.obj i), A.scale 1 x = x
  action : ∀ i (a : K) (b : K) (x : A.space.obj i), A.scale (a * b) x = A.scale a (A.scale b x)
  sum_scale : ∀ i (a : K) (b : K) (x : A.space.obj i), A.scale (a + b) x = A.add (A.scale a x) (A.scale b x)
  scale_sum : ∀ i (a : K) (x : A.space.obj i) (y : A.space.obj i), A.scale a (A.add x y) = A.add (A.scale a x) (A.scale a y)

theorem laws_iff : Satisfies A.ops laws ↔ A.ModuleLaws := by
  constructor
  · intro h
    constructor
    · apply (A.v_zero_iff).mp
      apply h
      simp [laws]
    · apply (A.v_neg_iff).mp
      apply h
      simp [laws]
    · apply (A.v_assoc_iff).mp
      apply h
      simp [laws]
    · apply (A.v_comm_iff).mp
      apply h
      simp [laws]
    · apply (A.v_sub_iff).mp
      apply h
      simp [laws]
    · apply (A.unit_iff).mp
      apply h
      simp [laws]
    · apply (A.action_iff).mp
      apply h
      simp [laws]
    · apply (A.sum_scale_iff).mp
      apply h
      simp [laws]
    · apply (A.scale_sum_iff).mp
      apply h
      simp [laws]
  · intro h p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (A.action_iff).mpr h.action
    rcases List.mem_cons.mp hp with rfl | hp
    · exact A.add_assoc_valid
    rcases List.mem_cons.mp hp with rfl | hp
    · exact A.add_comm_valid
    rcases List.mem_cons.mp hp with rfl | hp
    · exact A.add_neg_valid
    rcases List.mem_cons.mp hp with rfl | hp
    · exact A.add_zero_valid
    rcases List.mem_cons.mp hp with rfl | hp
    · exact A.dist_valid
    rcases List.mem_cons.mp hp with rfl | hp
    · exact A.field_valid
    rcases List.mem_cons.mp hp with rfl | hp
    · exact A.mul_assoc_valid
    rcases List.mem_cons.mp hp with rfl | hp
    · exact A.mul_comm_valid
    rcases List.mem_cons.mp hp with rfl | hp
    · exact A.mul_one_valid
    rcases List.mem_cons.mp hp with rfl | hp
    · exact A.nontrivial_valid
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (A.scale_sum_iff).mpr h.scale_sum
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (A.sum_scale_iff).mpr h.sum_scale
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (A.unit_iff).mpr h.unit
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (A.v_assoc_iff).mpr h.v_assoc
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (A.v_comm_iff).mpr h.v_comm
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (A.v_neg_iff).mpr h.v_neg
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (A.v_sub_iff).mpr h.v_sub
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (A.v_zero_iff).mpr h.v_zero
    cases hp

end Operations

def Linear.theoryModel (A : Linear K C) : A.symbols.model.TheoryModel laws where
  ops := A.symbols.ops
  laws := by
    apply A.symbols.laws_iff.mpr
    constructor
    · intro i x
      change A.space.obj i at x
      exact zero_add x
    · intro i x
      change A.space.obj i at x
      exact neg_add_cancel x
    · intro i x y z
      change A.space.obj i at x
      change A.space.obj i at y
      change A.space.obj i at z
      exact add_assoc x y z
    · intro i x y
      change A.space.obj i at x
      change A.space.obj i at y
      exact add_comm x y
    · intro i x y
      change A.space.obj i at x
      change A.space.obj i at y
      exact sub_eq_add_neg x y
    · intro i x
      change A.space.obj i at x
      exact one_smul K x
    · intro i a b x
      change A.space.obj i at x
      exact mul_smul a b x
    · intro i a b x
      change A.space.obj i at x
      exact add_smul a b x
    · intro i a x y
      change A.space.obj i at x
      change A.space.obj i at y
      exact smul_add a x y

#print axioms Operations.laws_iff
#print axioms Linear.theoryModel
end
end ToposProof.Representations
