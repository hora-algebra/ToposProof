import gravity.OverlapSyntax

/-! Coordinates may be compared off the zero locus of the field equation.
The first seven clauses of `full` supply the entire geometric input. -/
namespace ToposProof.Gravity.Overlap
open Base Model ChartProblem
universe u v

def split {g : Ctx} (p : Form g) : Form g × Form g :=
  match p with
  | .bin .conj l r => (l, r)
  | _ => (p, p)

def geometric : Form (aux :: args) := (split full).1

theorem chart : full = .bin .conj geometric (split full).2 := rfl

def left : Ren (aux :: args) params := fun i => i.s.s.s.s.s.s.s

def right : Ren (aux :: args) params
  | _, .z => .s (.s (.s .z))
  | _, .s .z => .s (.s (.s (.s .z)))
  | _, .s (.s .z) => .s (.s (.s (.s (.s .z))))
  | _, .s (.s (.s i)) => i.s.s.s.s.s.s.s.s.s.s

def conditions : Form params :=
  .bin .imp forward (.bin .imp backward (.bin .imp metric (.bin .imp square
    (.bin .imp cosmological (.bin .imp coupling (.bin .imp source residual))))))

def result : Form params := .bin .imp (ren left geometric) (.bin .imp (ren right geometric) conditions)

def goal : Form Koszul.ctx :=
  .bind .all (.bind .all (.bind .all (.bind .all (.bind .all (.bind .all (
    .bind .all (.bind .all (.bind .all (.bind .all (.bind .all (.bind .all result)))))))))))

variable {C : Base.{u,v}} [Topos C] {M : Model C} {U : C.Obj}

structure Local (M : Model C) (U : C.Obj) where
  data : C.Hom U (M.obj datum)
  fields : C.Hom U (M.obj state)
  inferred : C.Hom U (M.obj aux)
  point : C.Hom U (M.obj vector)

def assign (σ : M.Env fixed C.one) (a : Local M U) : M.Env (aux :: args) U :=
  (Family.assign σ a.data a.fields).cons a.inferred

def Geometric (σ : M.Env fixed C.one) (a : Local M U) : Prop :=
  Holds (eval geometric (assign σ a))

theorem of_exhibits {σ : M.Env fixed C.one} {a : Local M U}
    (h : Exhibits σ a.data a.fields a.inferred) : Geometric σ a := by
  rw [Exhibits, chart] at h
  exact ((hold_meet _ _).mp h).1

variable (σ : M.Env fixed C.one) (a b : Local M U) (P Q : C.Hom U (M.obj endo))

def overlap : M.Env params U :=
  (assign σ a).cons a.point |>.cons b.data |>.cons b.fields |>.cons b.inferred
    |>.cons b.point |>.cons P |>.cons Q

omit [Topos C] in
theorem first : (overlap σ a b P Q).renamed left = assign σ a := by
  apply Env.ext
  intro t i
  rfl

omit [Topos C] in
theorem second : (overlap σ a b P Q).renamed right = assign σ b := by
  apply Env.ext
  intro t i
  repeat' first | rfl | cases ‹Var _ _›

def Compatible : Prop :=
  let θ := overlap σ a b P Q
  Holds (eval forward θ) ∧ Holds (eval backward θ) ∧ Holds (eval metric θ) ∧
    Holds (eval square θ) ∧ Holds (eval cosmological θ) ∧ Holds (eval coupling θ) ∧
    Holds (eval source θ)

def SameResidual : Prop := Holds (eval residual (overlap σ a b P Q))

theorem apply_result (h : Holds (eval result (overlap σ a b P Q)))
    (g : Geometric σ a) (k : Geometric σ b)
    (change : Compatible σ a b P Q) : SameResidual σ a b P Q := by
  have h₁ : Holds (eval (ren left geometric) (overlap σ a b P Q)) := by
    rw [eval_ren, first]
    exact g
  have h₂ : Holds (eval (ren right geometric) (overlap σ a b P Q)) := by
    rw [eval_ren, second]
    exact k
  obtain ⟨x,y,m,t,l,c,s⟩ := change
  have fields := imply_mp (imply_mp h h₁) h₂
  exact imply_mp (imply_mp (imply_mp (imply_mp (imply_mp (imply_mp
    (imply_mp fields x) y) m) t) l) c) s

variable (ρ : M.Env Koszul.ctx C.one) (s : C.Hom C.one (M.obj total))
  (e : C.Hom C.one (M.obj axes))

theorem transfer (h : Holds (eval goal ρ)) (g : Geometric (frame ρ s e) a)
    (k : Geometric (frame ρ s e) b) (change : Compatible (frame ρ s e) a b P Q) :
    SameResidual (frame ρ s e) a b P Q := by
  have start := all_at.mp (all_here (all_here h s) e) (C.bang U) a.data
  have leftSide := all_here (all_here (all_here start a.fields) a.inferred) a.point
  have rightSide := all_here (all_here (all_here (all_here leftSide b.data) b.fields)
    b.inferred) b.point
  exact apply_result _ _ _ _ _ (all_here (all_here rightSide P) Q) g k change

#print axioms chart
#print axioms of_exhibits
#print axioms transfer
end ToposProof.Gravity.Overlap
