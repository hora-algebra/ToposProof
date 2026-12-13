import gravity.FlatSyntax

/-! Use a proof of the expanded equations to produce an actual map into
the solution object. The chart parameters are never specialized to points. -/
namespace ToposProof.Gravity.Flat
open ChartProblem Base Model
universe u v

def pack : ToposProof.Sub (aux :: args) context
  | _, .z => geometry
  | _, .s .z => fields
  | _, .s (.s .z) => sources
  | _, .s (.s (.s i)) => .var (.s (.s i))

def expanded : Form context := Products.reduce (sub pack full)

variable {C : Base.{u,v}} [Topos C] {M : Model C} {U W : C.Obj}
  (σ : M.Env fixed C.one) (g : C.Hom U (M.obj matrix))
  (v : C.Hom U (M.obj vector))

def input : M.Env context U := ((σ.pull (C.bang U)).cons g).cons v

def constant {F : C.Obj} (V : C.Obj) (z : C.Hom U F) :
    C.Hom U (C.exp V F) := C.curry (C.fst U V ≫ₜ z)

def configuration : C.Hom U (M.obj state) :=
  C.pair (constant (M.obj vector) g) (constant (M.obj vector) v)

theorem flat_fields : eval fields (input σ g v) = configuration g v := rfl

variable (ρ : M.Env Koszul.ctx C.one) (s : C.Hom C.one (M.obj total)) (e : C.Hom C.one (M.obj axes))

def vacuumData (U : C.Obj) : C.Hom U (M.obj datum) := C.bang U ≫ₜ eval vacuum ρ

theorem flat_data :
    eval sources (input (frame ρ s e) g v) = vacuumData ρ U := by
  rw [sources, input, eval_wk_cons, eval_wk_cons]
  rw [vacuumData, reindex]
  have same : (frame ρ s e).pull (C.bang U) =
      ((ρ.pull (C.bang U)).cons (C.bang U ≫ₜ s)).cons (C.bang U ≫ₜ e) := by
    apply Env.ext
    intro a i
    cases i with
    | z => rfl
    | s i => cases i <;> rfl
  rw [same, eval_wk_cons, eval_wk_cons]

theorem chart_solution (h : Holds (eval expanded (input (frame ρ s e) g v))) :
    ChartProblem.Satisfies (frame ρ s e) (vacuumData ρ U) (configuration g v) := by
  rw [expanded, Products.reduce_eval, eval_sub] at h
  unfold ChartProblem.Satisfies solution
  apply exists_here (eval geometry (input (frame ρ s e) g v))
  have same : (input (frame ρ s e) g v).substituted pack =
      (Family.assign (frame ρ s e) (vacuumData ρ U) (configuration g v)).cons
        (eval geometry (input (frame ρ s e) g v)) := by
    apply Env.ext
    intro a i
    cases i with
    | z => rfl
    | s i =>
      cases i with
      | z => rfl
      | s i =>
        cases i with
        | z => exact flat_data g v ρ s e
        | s i => repeat' first | rfl | cases ‹Var _ _›
  rwa [same] at h

omit [Topos C] in
theorem configuration_pull (k : C.Hom W U) :
    k ≫ₜ configuration g v = configuration (k ≫ₜ g) (k ≫ₜ v) := by
  simp only [configuration, comp_pair, constant, curry_pull, lift, ← assoc, pair_fst]

#print axioms chart_solution
#print axioms configuration_pull
end ToposProof.Gravity.Flat
