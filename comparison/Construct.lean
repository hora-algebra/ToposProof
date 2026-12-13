import comparison.Frame

/-! The inputs used by the linked laws are the interpreted component
terms. Compare the syntax before evaluating at a generalized element. -/
namespace ToposProof.Gravity.Jet
open GR.Synthetic GR.Synthetic.Formal Base Model Four Koszul Coordinates
noncomputable section
variable {X : Sheaf}

def sharpSub : ToposProof.Sub (jet :: dual :: ctx) (jet :: mat :: sumTy :: ctx)
  | _, .z => .var .z
  | _, .s .z => wk Components.matrix
  | _, .s (.s v) => .var (.s (.s (.s v)))

theorem compute_symbols (h : Hom X Four.Matrix) (dg : Hom X Cube) :
    MakeSymbols.valid (sumOp X) h dg (Coordinates.coefficients h dg) := by
  have same : MakeSymbols.term =
      .bin .eq (wk (sub sharpSub Components.gamma)) (.var .z) := rfl
  unfold MakeSymbols.valid
  rw [same, eq_eval, MakeSymbols.data, eval_wk_cons, head_eval, eval_sub]
  unfold Coordinates.coefficients
  apply congrArg (eval Components.gamma)
  apply Env.ext
  intro i v
  cases v with
  | z => rfl
  | s v =>
    cases v with
    | z =>
      exact eval_wk_cons Components.matrix (matrixEnv h) (b := jet) dg
    | s v => repeat' first | rfl | cases ‹Var _ _›

theorem compute_extension (M : Hom X Cube) :
    MakeExtension.valid (sumOp X) M (extension M) := by
  have same : MakeExtension.term = .bin .eq (wk Components.extend) (.var .z) := rfl
  unfold MakeExtension.valid
  rw [same, eq_eval, MakeExtension.data, eval_wk_cons, head_eval]
  rfl

theorem compute_speed (D : Hom X Table) :
    MakeSpeed.valid (sumOp X) D (rates D) := by
  have same : MakeSpeed.term = .bin .eq (wk Components.rates) (.var .z) := rfl
  unfold MakeSpeed.valid
  rw [same, eq_eval, MakeSpeed.data, eval_wk_cons, head_eval]
  rfl

abbrev Nearby := functions V (functions delta ΓSpace)

def edge (G : Hom X ΓSpace) (P : Hom X Rate) : Hom X Nearby :=
  eval Components.edge ((environment X).cons (a := ΓType) G |>.cons (a := rateTy) P)

theorem compute_edge (G : Hom X ΓSpace) (P : Hom X Rate) :
    MakeEdge.valid G P (edge G P) := by
  have same : MakeEdge.term = .bin .eq (wk Components.edge) (.var .z) := rfl
  unfold MakeEdge.valid
  rw [same, eq_eval, MakeEdge.data, eval_wk_cons, head_eval]
  rfl

theorem compute_curve (G : Hom X ΓSpace) (P : Hom X Rate) :
    MakeCurve.valid G P (curve G P) := by
  have same : MakeCurve.term = .bin .eq (wk Components.curve) (.var .z) := rfl
  unfold MakeCurve.valid
  rw [same, eq_eval, MakeCurve.data, eval_wk_cons, head_eval]
  rfl

theorem compute_ricci (C : Hom X Rate) :
    MakeRicci.valid (sumOp X) (axes X) C (ric C) := by
  have same : MakeRicci.term = .bin .eq (wk Components.ric) (.var .z) := rfl
  unfold MakeRicci.valid
  rw [same, eq_eval, MakeRicci.data, eval_wk_cons, head_eval]
  rfl

def keepMatrix : Ren (mat :: sumTy :: ctx) (pairTy :: mat :: mat :: sumTy :: ctx)
  | _, .z => .s .z
  | _, .s v => .s (.s (.s v))

def raiseSub : ToposProof.Sub (pairTy :: dual :: mat :: sumTy :: ctx)
    (pairTy :: mat :: mat :: sumTy :: ctx)
  | _, .z => .var .z
  | _, .s .z => ren keepMatrix Components.matrix
  | _, .s (.s v) => .var (.s (.s v))

theorem compute_scalar (h : Hom X Four.Matrix) (T : Hom X Form₂) :
    MakeScalar.valid (sumOp X) (axes X) h T (scalar h T) := by
  have same : MakeScalar.term =
      .bin .eq (wk (sub raiseSub Components.scalar)) (.var .z) := rfl
  unfold MakeScalar.valid
  rw [same, eq_eval, MakeScalar.data, eval_wk_cons, head_eval, eval_sub]
  unfold Coordinates.scalar
  apply congrArg (eval Components.scalar)
  apply Env.ext
  intro i v
  cases v with
  | z => rfl
  | s v =>
    cases v with
    | z =>
      change eval (ren keepMatrix Components.matrix)
        (((matrixEnv (axes X)).cons (a := mat) h).cons (a := pairTy) T) = mul h
      rw [eval_ren, Coordinates.mul]
      apply congrArg (eval Components.matrix)
      apply Env.ext
      intro i v
      repeat' first | rfl | cases ‹Var _ _›
    | s v => repeat' first | rfl | cases ‹Var _ _›

#print axioms compute_symbols
#print axioms compute_extension
#print axioms compute_speed
#print axioms compute_edge
#print axioms compute_curve
#print axioms compute_ricci
#print axioms compute_scalar
end
end ToposProof.Gravity.Jet
