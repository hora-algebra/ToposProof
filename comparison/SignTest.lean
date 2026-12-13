import comparison.TimeLaws
import comparison.Positive
import GR.SheafObserver

/-! In the smooth model, the internal sign predicate agrees exactly with
strict negativity on all reductions. The reciprocal square root provides
one particular global witness. The general existential rule remains local. -/
namespace ToposProof.Gravity.Order
open GR.Synthetic GR.Synthetic.Formal Base Model Four Coordinates Koszul
noncomputable section
variable {X Y : Sheaf} {A : Stage}

abbrev argument (f : Hom X line) := (environment X).cons (a := r) f

def Strict (f : Hom X line) : Prop := Holds (eval negative (argument f))

theorem unit_square (f : Hom X line) :
    Strict f ↔ Holds (eval unitSquare (argument f)) := by
  have k := all_at.mp (sign_law I) (E.bang X) f
  have h := and_eval.mp k
  exact ⟨imply_mp h.1, imply_mp h.2⟩

def law (f : Hom X line) : Hom (pairSheaf X line) line where
  app p := (p.2 * p.2) * -(f.app p.1)
  natural {A B} φ p := by
    change subst φ _ = _
    rw [map_mul, map_mul, map_neg]
    exact congrArg (fun t => (subst φ p.2 * subst φ p.2) * -t) (f.natural φ p.1)

theorem strict_def (f : Hom X line) :
    Strict f ↔ Holds (existsP (E := E) (X := X) (A := line)
      (equal (E := E) (A := line) (X := pairSheaf X line)
        (law f) (unit.comp (E.bang _)))) := Iff.rfl

theorem negative_real (u t : ℝ) (e : t * t * -u = 1) : u < 0 := by
  by_contra! h
  have a := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg t) (neg_nonpos.mpr h)
  rw [e] at a
  exact one_pos.not_ge a

theorem reduced {f : Hom X line} (h : Strict f) (x : X.space.obj A)
    (T : Test) (φ : Arrow A T.alg) (p : GR.Smooth.Point T.dom) :
    observe T φ p (f.app x) < 0 := by
  have t := (holds_iff _).mp ((strict_def f).mp h) A x
  obtain ⟨U,i,hp,y,hy⟩ := (forces_exists _ _).mp t T φ p
  let a := (T.res i).comp φ
  let z : GR.Smooth.Point U := ⟨p.val, hp⟩
  let u := observe (T.sub U) (Arrow.id _) z
  have eq : y * y * -(f.app (X.space.map a x)) = 1 := (forces_equal _ _ _).mp hy
  have e := congrArg u eq
  rw [map_mul, map_mul, map_neg, map_one, ← f.natural] at e
  rw [← observe_cut T φ (f.app x) i z]
  exact negative_real _ _ e

theorem positive_iff (f : Hom X line) :
    Strict f ↔ ∀ (A : Stage) (x : X.space.obj A), Positive (-(f.app x)) := by
  constructor
  · intro h A x T φ p
    rw [map_neg, neg_pos]
    exact reduced h x T φ p
  · intro h
    let t : Hom X line := {
      app := fun {A} x => scale (-(f.app x)) (h A x)
      natural := by
        intro A B φ x
        change subst φ _ = _
        rw [scale_natural]
        have e : subst φ (-(f.app x)) = -(f.app (X.space.map φ x)) := by
          rw [map_neg]
          exact congrArg Neg.neg (f.natural φ x)
        exact (show ∀ (a b : R.obj B) (p : Positive a) (q : Positive b),
          a = b → scale a p = scale b q from fun _ _ _ _ eq => by cases eq; rfl) _ _ _ _ e }
    apply (strict_def f).mpr
    apply exists_intro t
    rw [equal_pull]
    apply (hold_equal _ _).mpr
    exact Morph.ext fun A x => scale_law _ (h A x)

theorem reductions (f : Hom X line) :
    Strict f ↔ ∀ (A : Stage) (x : X.space.obj A)
      (T : Test) (φ : Arrow A T.alg) (p : GR.Smooth.Point T.dom), observe T φ p (f.app x) < 0 := by
  rw [positive_iff]
  simp only [Positive, map_neg, neg_pos]

abbrev carrier (Z : Space.{0}) : Sheaf := ⟨complete Z, complete_sheaf Z⟩

theorem negative_iff {Z : Space.{0}} (f : FunctionOn Z) :
    Strict (X := carrier Z) f ↔ Formal.Negative f :=
  reductions _

def CrossNegative {Z : Space.{0}} (q : Pairing Z) (v w : Formal.Section Z) : Prop :=
  Strict (X := carrier Z) (inner q v w)

theorem coorientation {Z : Space.{0}} (q : Pairing Z) (v w : Formal.Section Z) :
    CrossNegative q v w ↔ Formal.Cooriented q v w :=
  negative_iff _

theorem timelike {Z : Space.{0}} (q : Pairing Z) (v : Formal.Section Z) :
    CrossNegative q v v ↔ Formal.Observer q v :=
  coorientation _ _ _

def observers : ToposProof.Sub (r :: ctx) (vec :: pairTy :: ctx)
  | _, .z => .bin .app (.bin .app (.var (.s .z)) (.var .z)) (.var .z)
  | _, .s i => .var (.s (.s i))

theorem observer_iff (q : Hom X Form₂) (v : Hom X V) :
    Holds (eval observer ((Lorentz.formEnv q).cons (a := vec) v)) ↔
      Strict (apply₂ q v v) := by
  have eq : observer = sub observers negative := rfl
  rw [eq, eval_sub]
  unfold Strict
  apply iff_of_eq
  apply congrArg Holds
  apply congrArg (eval negative)
  apply Env.ext
  intro a i
  cases i <;> rfl

/-- Internal existence of a timelike vector yields a section over a
cover. No observer over X is selected by this theorem. -/
theorem local_observer {q : Hom X Form₂} (h : Lorentz.HasFrame q) :
    ∃ (Y : Sheaf) (s : Hom Y X) (_ : E.Epi s) (v : Hom Y V),
      Strict (apply₂ (q.comp s) v v) := by
  have at_q := all_at.mp (local_law I) (E.bang X) q
  have obs : Holds (eval (.bind .ex observer) (Lorentz.formEnv q)) := imply_mp at_q h
  obtain ⟨Y,s,hs,v,hv⟩ := local_at.mp obs
  refine ⟨Y,s,hs,v,(observer_iff _ _).mp ?_⟩
  have e : (Lorentz.formEnv q).pull s = Lorentz.formEnv (q.comp s) := by
    apply Env.ext
    intro a i
    cases i <;> rfl
  rw [e] at hv
  exact hv

#print axioms unit_square
#print axioms reductions
#print axioms timelike
#print axioms local_observer
end
end ToposProof.Gravity.Order
