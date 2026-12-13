import comparison.Fibre

/-! Relative Einstein data on X × V. All algebraic operations below
take place at the generic point of that product. The two varying field
inputs B and Γ are evaluated along the spacetime factor. -/
namespace ToposProof.Gravity.Relative
open Base Model Four Coordinates Koszul ChartProblem
noncomputable section

variable {X : Sheaf}
abbrev arrow {A : Sheaf} (f : Hom (World X) A) :=
  E.comp (E.fst X V) (E.curry f)
abbrev here (X : Sheaf) := E.snd X V

def displaced (F : Hom (World X) ΓSpace) : Hom (World X) Jet.Nearby :=
  eval Vertical.Terms.along ((environment (World X)).cons (a := .arr vec ΓType)
    (arrow F) |>.cons (a := vec) (here X))

def SymmetricConnection (G : Hom X ΓSpace) : Prop :=
  Holds (eval Vertical.Terms.symmetric ((environment X).cons (a := ΓType) G))

def Preserves (B : Hom (World X) Form₂) (F : Hom (World X) ΓSpace) : Prop :=
  Holds (eval Vertical.Terms.parallel ((environment (World X)).cons (a := .arr vec pairTy)
    (arrow B) |>.cons (a := vec) (here X) |>.cons (a := ΓType) F |>.cons (a := pairTy) B))

def Contracts (C : Hom X Rate) (A : Hom X Form₂) : Prop :=
  Holds (eval Vertical.traceLaw (Jet.RicciTrace.data (sumOp X) C A))

def Raises (B A : Hom X Form₂) (z : Hom X line) : Prop :=
  Holds (eval Vertical.Terms.scalar ((environment X).cons (a := sumTy) (sumOp X)
    |>.cons (a := pairTy) B |>.cons (a := pairTy) A |>.cons (a := r) z))

def Equation (B A : Hom X Form₂) (z l k : Hom X line) (S : Hom X Form₂) : Prop :=
  Holds (eval Vertical.Terms.equation ((environment X).cons (a := pairTy) B
    |>.cons (a := pairTy) A |>.cons (a := r) z |>.cons (a := r) l |>.cons (a := r) k
    |>.cons (a := pairTy) S))

def Geometric (m : Fields X) (a : Extra X) : Prop :=
  Perfect (matrix m) ∧ pairing a = Coordinates.form (matrix m) ∧
  (Jet.ConnectionLinear.valid (symbols a) ∧ SymmetricConnection (symbols a) ∧
    Preserves (pairing a) (symbols a)) ∧
  Jet.Measured.valid (symbols a) (displaced (symbols a)) (tensor a) ∧
  Contracts (tensor a) (ricci a) ∧ Raises (pairing a) (ricci a) (scalar a)

def Physical (p : Data X) (m : Fields X) (a : Extra X) : Prop :=
  (Lorentz.HasFrame (pairing a) ∧ Order.Strict (apply₂ (pairing a) (velocity m) (velocity m))) ∧
  Jet.RicciLinear.valid (source p) ∧
  Equation (pairing a) (ricci a) (scalar a) (cosmological p) (coupling p) (source p)

def Laws (p : Data X) (m : Fields X) (a : Extra X) := Geometric m a ∧ Physical p m a

variable (p : Given X) (m : Unknown X) (a : Aux X)

theorem read_standard (c : Law I Jet.CoordinateSystem.goal) :
    Holds (eval Vertical.standard (initial p m a)) := by
  rw [Vertical.standard, initial, Family.assign, eval_wk_cons, eval_wk_cons, eval_wk_cons]
  have same : Flat.settings.pull (E.bang X) = Jet.System.data (sumOp X) (Coordinates.axes X) := by
    apply Env.ext
    intro i j
    cases j with
    | z => rfl
    | s j => cases j <;> rfl
  rw [same]
  exact Jet.standard_from c X

set_option maxHeartbeats 1000000 in
theorem geometric (c : Law I Jet.CoordinateSystem.goal) :
    Holds (eval Vertical.geometric (initial p m a)) ↔
      Geometric (fieldsOn m) (extraOn a) := by
  simp only [Vertical.geometric, and_eval, each, read_standard p m a c, true_and]
  unfold Geometric
  refine and_congr ?_ (and_congr ?_ (and_congr (and_congr ?_ (and_congr ?_ ?_))
    (and_congr ?_ (and_congr ?_ ?_))))
  · change Holds (eval Vertical.perfect (input p m a)) ↔ _
    simp only [Vertical.perfect, eval_sub, push_eval, operations]
    rfl
  · change Holds (eval Vertical.represents (input p m a)) ↔ _
    simp only [Vertical.represents, eq_eval, eval_sub, push_eval, operations]
    rfl
  · change Holds (eval Vertical.linear (input p m a)) ↔ _
    simp only [Vertical.linear, eval_sub, push_eval, operations]
    rfl
  · change Holds (eval Vertical.torsion (input p m a)) ↔ _
    simp only [Vertical.torsion, eval_sub, push_eval, operations]
    rfl
  · change Holds (eval Vertical.parallel (input p m a)) ↔ _
    simp only [Vertical.parallel, eval_sub, push_eval, operations, read_metric]
    rfl
  · change Holds (eval Vertical.measured (input p m a)) ↔ _
    simp only [Vertical.measured, Vertical.far, eval_sub, push_eval, operations, read_connection]
    rfl
  · change Holds (eval Vertical.contraction (input p m a)) ↔ _
    simp only [Vertical.contraction, eval_sub, push_eval, operations]
    rfl
  · change Holds (eval Vertical.scalar (input p m a)) ↔ _
    simp only [Vertical.scalar, eval_sub, push_eval, operations]
    rfl

theorem physical :
    Holds (eval Vertical.physical (initial p m a)) ↔
      Physical (dataOn p) (fieldsOn m) (extraOn a) := by
  simp only [Vertical.physical, and_eval, each]
  refine and_congr (and_congr ?_ ?_) (and_congr ?_ ?_)
  · change Holds (eval Vertical.signature (input p m a)) ↔ _
    simp only [Vertical.signature, eval_sub, push_eval, operations]
    rfl
  · change Holds (eval Vertical.observer (input p m a)) ↔ _
    simp only [Vertical.observer, eval_sub, push_eval, operations]
    exact Order.observer_iff _ _
  · change Holds (eval Vertical.bilinear (input p m a)) ↔ _
    simp only [Vertical.bilinear, eval_sub, push_eval, operations]
    rfl
  · change Holds (eval Vertical.field (input p m a)) ↔ _
    simp only [Vertical.field, eval_sub, push_eval, operations]
    rfl

theorem exhibits (c : Law I Jet.CoordinateSystem.goal) :
    Exhibits Flat.settings p m a ↔ Laws (dataOn p) (fieldsOn m) (extraOn a) := by
  rw [Exhibits, Vertical.original, and_eval]
  exact and_congr (geometric p m a c) (physical p m a)

#print axioms exhibits
end
end ToposProof.Gravity.Relative
