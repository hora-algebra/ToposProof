import gravity.FlatSolution
import comparison.Frame
import comparison.SignTest

/-! Specialize a constant-in-spacetime solution in arbitrary smooth
parameters, keeping the observer and the matrix free. -/
namespace ToposProof.Gravity.Flat
open GR.Synthetic GR.Synthetic.Formal Base Model Four Koszul Coordinates
noncomputable section
variable {X : Sheaf}

def matrixRen : Ren (mat :: sumTy :: ctx) context
  | _, .z => .s .z
  | _, .s i => .s (.s (.s i))

def see : ToposProof.Sub (vec :: pairTy :: ctx) context
  | _, .z => .var .z
  | _, .s .z => ren matrixRen Components.pair
  | _, .s (.s i) => .var (.s (.s (.s (.s i))))

def goal : Form ctx :=
  .bind (.all (a := sumTy)) (.bind (.all (a := mat)) (.bind (.all (a := mat))
    (.bind (.all (a := vec))
      (.bin .imp (wk (wk Conditions.standard)) (.bin .imp (ren matrixRen Conditions.signature)
        (.bin .imp (sub see Order.observer) expanded))))))

abbrev settings := ChartProblem.frame (ops I) (sumOp E.one) (axes E.one)

variable (g : Hom X Four.Matrix) (v : Hom X V)

theorem standard (c : Law I Jet.CoordinateSystem.goal) :
    Holds (eval (wk (b := vector) (wk (b := matrix) Conditions.standard)) (input settings g v)) := by
  have same : settings.pull (E.bang X) = Jet.System.data (sumOp X) (axes X) := by
    apply Env.ext
    intro a i
    cases i with
    | z => rfl
    | s i => cases i <;> rfl
  rw [input, eval_wk_cons, eval_wk_cons, same]
  exact Jet.standard_from c X

theorem measures : (input settings g v).renamed matrixRen = matrixEnv g := by
  apply Env.ext
  intro a i
  repeat' first | rfl | cases ‹Var _ _›

theorem observes : (input settings g v).substituted see =
    (Lorentz.formEnv (form g)).cons (a := vec) v := by
  apply Env.ext
  intro a i
  cases i with
  | z => rfl
  | s i =>
    cases i with
    | z =>
      change eval (ren matrixRen Components.pair) (input settings g v) = form g
      rw [eval_ren, measures]
      rfl
    | s i => repeat' first | rfl | cases ‹Var _ _›

theorem solves (c : Law I Jet.CoordinateSystem.goal) (h : Law I goal)
    (m : Lorentz.Signature g) (time : Order.Strict (apply₂ (form g) v v)) :
    ChartProblem.Satisfies settings (vacuumData (ops I) X)
      (configuration (M := model I) g v) := by
  apply chart_solution
  have base := all_here (all_here h (sumOp E.one)) (axes E.one)
  have value := all_here (all_at.mp base (E.bang X) g) v
  have step := imply_mp value (standard g v c)
  refine imply_mp (imply_mp step ?_) ?_
  · change Holds (eval (ren matrixRen Conditions.signature) (input settings g v))
    rw [eval_ren, measures]
    exact m
  · change Holds (eval (sub see Order.observer) (input settings g v))
    rw [eval_sub, observes]
    exact (Order.observer_iff _ _).mpr time

#print axioms solves
end
end ToposProof.Gravity.Flat
