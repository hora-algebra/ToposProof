import metatheory.Description

/-! Read nested universals at several inputs in one and the same
generalized context. A subsequent change of stage moves all inputs. -/
namespace ToposProof
open Base Model
universe u v
variable {E : Base.{u,v}} {M : Model E} {g : Ctx} {X Y : E.Obj}
  {a b c d : Ty} {ρ : M.Env g X}

theorem Model.Env.pull_cons (ρ : M.Env g X) (x : E.Hom X (M.obj a)) (k : E.Hom Y X) :
    (ρ.cons x).pull k = (ρ.pull k).cons (k ≫ₜ x) := by
  apply Env.ext
  intro t i
  cases i <;> rfl

variable [Topos E]

theorem two_at {p : Form (b :: a :: g)} :
    Holds (eval (.bind .all (.bind .all p)) ρ) ↔
      ∀ {U} (s : E.Hom U X) (x : E.Hom U (M.obj a)) (y : E.Hom U (M.obj b)),
        Holds (eval p (((ρ.pull s).cons x).cons y)) := by
  constructor
  · exact fun h _ s x y => all_here (all_at.mp h s x) y
  intro h
  apply all_at.mpr
  intro U s x
  apply all_at.mpr
  intro T k y
  rw [Env.pull_cons, Env.pull_pull]
  exact h _ _ _

theorem four_at {p : Form (d :: c :: b :: a :: g)} :
    Holds (eval (.bind .all (.bind .all (.bind .all (.bind .all p)))) ρ) ↔
      ∀ {U} (s : E.Hom U X) (x : E.Hom U (M.obj a)) (y : E.Hom U (M.obj b))
        (z : E.Hom U (M.obj c)) (w : E.Hom U (M.obj d)),
        Holds (eval p (((((ρ.pull s).cons x).cons y).cons z).cons w)) := by
  constructor
  · exact fun h _ s x y z w => all_here (all_here (two_at.mp h s x y) z) w
  intro h
  apply two_at.mpr
  intro U s x y
  apply two_at.mpr
  intro T k z w
  rw [Env.pull_cons, Env.pull_cons, Env.pull_pull]
  exact h _ _ _ _ _

#print axioms two_at
#print axioms four_at
end ToposProof
