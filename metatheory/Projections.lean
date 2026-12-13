import metatheory.Semantics

/-! A small verified simplifier for product projections in typed terms.
It allows a certificate about separate maps to be used at a tuple of
actual data, including under binders. -/
namespace ToposProof.Products
open Base Model
universe u v
variable {g : Ctx} {a b : Ty}

def project (op : Unary a b) (t : Tm g a) : Tm g b := by
  cases t with
  | var x => exact .un op (.var x)
  | lit n => exact .un op (.lit n)
  | un f x => exact .un op (.un f x)
  | bind f x => exact .un op (.bind f x)
  | bin f x y =>
    cases f with
    | pair => cases op with
      | fst => exact x
      | snd => exact y
    | app => exact .un op (.bin .app x y)
    | eq | conj | disj | imp => cases op

def reduce {g : Ctx} {a : Ty} : Tm g a → Tm g a
  | .var x => .var x
  | .lit n => .lit n
  | .un op t => project op (reduce t)
  | .bin op t w => .bin op (reduce t) (reduce w)
  | .bind op t => .bind op (reduce t)

variable {E : Base.{u,v}} [Topos E] {M : Model E} {U : E.Obj}

theorem project_eval (op : Unary a b) (t : Tm g a) (ρ : M.Env g U) :
    eval (project op t) ρ = M.interpUnary op (eval t ρ) := by
  cases op <;> cases t <;> try rfl
  all_goals
    cases ‹Binary _ _ _›
    · first | exact (E.pair_fst _ _).symm | exact (E.pair_snd _ _).symm
    · rfl

theorem reduce_eval (t : Tm g a) (ρ : M.Env g U) :
    eval (reduce t) ρ = eval t ρ := by
  induction t generalizing U with
  | var | lit => rfl
  | un op t ih => rw [reduce, project_eval, ih, eval]
  | bin op t w ih iw => rw [reduce, eval, ih, iw, eval]
  | bind op t ih => rw [reduce, eval, ih, eval]

#print axioms reduce_eval
end ToposProof.Products
