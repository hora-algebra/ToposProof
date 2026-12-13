import metatheory.Description

/-! An explicit uniqueness formula turns local auxiliary witnesses into
one section, with a universal statement about all its restrictions. -/
namespace ToposProof.Functional
open Base Model
universe u v
variable {E : Base.{u,v}} [Topos E] {M : Model E}
  {U V : E.Obj} {g : Ctx} {a : Ty}

def right : Ren (a :: g) (a :: a :: g)
  | _, .z => .z
  | _, .s i => .s (.s i)

def singleValued (p : Form (a :: g)) : Form g :=
  .bind .all (.bind .all (.bin .imp (wk p) (.bin .imp (ren right p)
    (.bin .eq (.var (.s .z)) (.var .z)))))

variable {p : Form (a :: g)} {ρ : M.Env g U}

theorem unique (h : Holds (eval (singleValued p) ρ)) (s : E.Hom V U)
    {x y : E.Hom V (M.obj a)}
    (hx : Holds (eval p ((ρ.pull s).cons x))) (hy : Holds (eval p ((ρ.pull s).cons y))) :
    x = y := by
  have rule := all_here (all_at.mp h s x) y
  have left : Holds (eval (wk p) (((ρ.pull s).cons x).cons (a := a) y)) := by
    rwa [eval_wk_cons]
  have rhs : Holds (eval (ren right p) (((ρ.pull s).cons x).cons (a := a) y)) := by
    rw [eval_ren]
    have swap : ((((ρ.pull s).cons x).cons y).renamed right) = (ρ.pull s).cons y := by
      apply Env.ext
      intro b i
      cases i <;> rfl
    rwa [swap]
  exact (hold_equal x y).mp (imply_mp (imply_mp rule left) rhs)

theorem section_iff (h : Holds (eval (singleValued p) ρ)) :
    Holds (eval (.bind .ex p) ρ) ↔
      ∃ x : E.Hom U (M.obj a), Holds (eval p (ρ.cons x)) ∧
        ∀ {W} (s : E.Hom W U) (y : E.Hom W (M.obj a)),
          Holds (eval p ((ρ.pull s).cons y)) → y = s ≫ₜ x := by
  refine ⟨fun total => ?_, fun ⟨x,hx,_⟩ => exists_here x hx⟩
  have single : ∀ {W} (s : E.Hom W U) (x y : E.Hom W (M.obj a)),
      Holds (E.pair s x ≫ₜ eval p (ρ.up a)) →
      Holds (E.pair s y ≫ₜ eval p (ρ.up a)) → x = y := by
    intro W s x y
    rw [eval_pair, eval_pair]
    exact unique h s
  obtain ⟨x,hx⟩ := describe _ total single
  rw [eval_pair, Env.pull_id] at hx
  refine ⟨x,hx,?_⟩
  intro W s y hy
  apply unique h s hy
  have k := Base.pull hx s
  rw [reindex] at k
  have e : (ρ.cons x).pull s = (ρ.pull s).cons (s ≫ₜ x) := by
    apply Env.ext
    intro b i
    cases i <;> rfl
  rwa [e] at k

#print axioms unique
#print axioms section_iff
end ToposProof.Functional
