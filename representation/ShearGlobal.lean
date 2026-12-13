import representation.ShearInternal
import representation.ShearExact

/-! The very formula witnessed after passage to a cover has no
global witness. Evaluate the formula on two coordinate vectors. -/
namespace ToposProof.Representations.Shear
open Presheaf Base Model VectorSyntax
noncomputable section

abbrev EndPoint := Map (const Site PUnit) (expo A.space A.space)

def evalEnd (f : EndPoint) : Map A.space A.space :=
  ap (E := Psh) (Psh.comp (Psh.bang A.space) f) (ident A.space)

def firstVector : Map (const Site PUnit) A.space where
  app _ := ((1,0) : Plane)
  natural g _ := by
    change ((1,0) : Plane) = T (show G from g).toAdd (1,0)
    simp

theorem no_global_projection (f : EndPoint)
    (h : Holds (eval VectorSyntax.retract (params.cons (a := endTy) f))) : False := by
  simp only [VectorSyntax.retract, eval, interpBinary, interpBind, hold_meet,
    hold_every, hold_equal] at h
  let p : Plane → Plane := (evalEnd f).app (i := ())
  have add (x y : Plane) : p (x + y) = p x + p y := by
    have e := congrArg (fun u => u.app (i := ()) ((PUnit.unit,x),y)) h.1.1
    change p (T 0 x + y) = T 0 (p x) + p y at e
    simpa only [identity] using e
  have fixes : p (1,0) = (1,0) := by
    have e := (hold_imply _ _).mp h.2.2 (Psh.pair (Psh.ident Psh.one) firstVector)
      ((holds_iff _).mpr (fun _ _ => rfl))
    rw [equal_pull, hold_equal] at e
    exact congrArg (fun u => u.app (i := ()) PUnit.unit) e
  have landing : p (0,1) ∈ axis := (holds_iff _).mp h.2.1 () (PUnit.unit,(0,1))
  have eq : p (T 1 (0,1)) = T 1 (p (0,1)) :=
    (evalEnd f).natural (i := ()) (j := ()) (Multiplicative.ofAdd (1 : ℤ)) (0,1)
  have vec : T 1 (0,1) = (1,0) + ((0,1) : Plane) := by simp
  rw [vec, add, fixes, (fixed_axis _).mpr landing] at eq
  exact one_ne_zero (α := ℂ) (congrArg Prod.fst (add_right_cancel (eq.trans (zero_add _).symm)))

theorem internal_vs_global :
    Holds (eval retracts params) ∧
    ¬ ∃ f : EndPoint, Holds (eval VectorSyntax.retract (params.cons (a := endTy) f)) :=
  ⟨local_retraction, fun ⟨f, h⟩ => no_global_projection f h⟩

#print axioms internal_vs_global
end
end ToposProof.Representations.Shear
