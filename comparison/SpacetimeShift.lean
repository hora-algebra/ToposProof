import comparison.RelativeLaws
import metatheory.Several

/-! The parameter never advances on either edge of the square.
In both the metric test and the curvature test only the spacetime
coordinate changes. -/
namespace ToposProof.Gravity.Relative
open GR.Synthetic GR.Synthetic.Formal Base Model Four Coordinates Koszul
noncomputable section
variable {X Y Z : Sheaf}

def step (p : Hom Y (World X)) (u : Hom Y V) (h : Hom Y delta) : Hom Y (World X) :=
  E.pair (one p) (Jet.advance (two p) h u)

theorem vertical (p : Hom Y (World X)) (u : Hom Y V) (h : Hom Y delta) :
    one (step p u h) = one p := rfl

theorem step_natural (s : Hom X Z) (p : Hom Y (World X)) (u : Hom Y V) (h : Hom Y delta) :
    E.comp (step p u h) (lift (E := E) s V) =
      step (E.comp p (lift (E := E) s V)) u h := rfl

private theorem vector_eval {g : Ctx} (t : Tm (j :: g) r) (ρ : (model I).Env g X) :
    eval (.bind .lam t) ρ = tabulate fun k => eval t (ρ.cons (a := j) (fixed X k)) := by
  apply Coordinates.ext
  intro k
  rw [entry]
  exact Coordinates.beta _ _ _

private theorem call_arrow {A : Sheaf} (F : Hom (World X) A) (p : Hom Y (World X)) (x : Hom Y V) :
    call ((arrow F).comp p) x = F.comp (E.pair (one p) x) :=
  curry_apply (E := E) F (one p) x

theorem displaced_step (F : Hom (World X) ΓSpace) (p : Hom Y (World X))
    (u : Hom Y V) (h : Hom Y delta) :
    call (call ((displaced F).comp p) u) h = F.comp (step p u h) := by
  unfold displaced
  rw [show ∀ {g : Ctx} {b : Ty} (t : Tm g b) (ρ : (model I).Env g (World X)),
    (eval t ρ).comp p = eval t (ρ.pull p) from fun t ρ => Model.reindex t ρ p]
  simp only [Vertical.Terms.along, Coordinates.beta, apply_eval, vector_eval, Env.pull_cons,
    head_eval, tail_eval]
  exact call_arrow F p (Jet.advance (two p) h u)

def carry (F : Hom (World X) ΓSpace) (p : Hom Y (World X))
    (u : Hom Y V) (h : Hom Y delta) (v : Hom Y V) :=
  Jet.carry v h (apply₂ (F.comp p) u v)

def IsParallel (B : Hom (World X) Form₂) (F : Hom (World X) ΓSpace) :=
  ∀ {Y : Sheaf} (p : Hom Y (World X)) (u : Hom Y V) (h : Hom Y delta) (v w : Hom Y V),
    apply₂ (B.comp (step p u h)) (carry F p u h v) (carry F p u h w) =
      apply₂ (B.comp p) v w

theorem preserves_iff (B : Hom (World X) Form₂) (F : Hom (World X) ΓSpace) :
    Preserves B F ↔ IsParallel B F := by
  unfold Preserves Vertical.Terms.parallel IsParallel
  rw [four_at]
  refine forall_congr' fun Y => forall_congr' fun p => forall_congr' fun u =>
    forall_congr' fun h => forall_congr' fun v => forall_congr' fun w => ?_
  simp only [eq_eval, vector_eval, apply_eval, Env.pull_cons, head_eval, tail_eval]
  simp only [carry, Jet.carry, sub_eq_add_neg]
  rw [show B.comp (step p u h) = call ((arrow B).comp p) (Jet.advance (two p) h u)
    from (call_arrow B p _).symm]
  rfl

#print axioms vertical
#print axioms step_natural
#print axioms displaced_step
#print axioms preserves_iff
end
end ToposProof.Gravity.Relative
