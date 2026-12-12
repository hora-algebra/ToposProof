import GR.SheafUnits

/-!
# Locality, apartness and nontriviality of the line

Being a unit is equivalent to internal negation of being zero.
The disjunction in the local ring law admits different witnesses on
different opens. A section over an empty open demands special care
because falsity holds in that context.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
variable {A B : Stage}

def unitP : Predicate R where
  test x := IsUnit x
  stable φ _ h := h.map (subst φ)

def zeroP : Predicate R where
  test x := x = 0
  stable φ _ h := (congrArg (subst φ) h).trans (map_zero (subst φ))

theorem local_zero : Local zeroP := by
  intro A x h
  apply line_sheaf.separated h
  intro B φ a
  exact (show subst φ x = 0 from a).trans (map_zero (subst φ)).symm

theorem local_unit : Local unitP := by
  intro A x h
  apply (unit_test x).mpr
  intro T φ p
  obtain ⟨V,i,m,u⟩ := h T φ p
  have e := (unit_test (subst ((T.res i).comp φ) x)).mp u (T.sub V) (Arrow.id _) ⟨p.val,m⟩
  exact (observe_cut T φ x i ⟨p.val,m⟩) ▸
    (show observe (T.sub V) ((T.res i).comp φ) ⟨p.val,m⟩ x ≠ 0 from e)

def collapse (T : Test) (p : Point T.dom) : Arrow T.alg (chartStage T.dom) :=
  (classify (S:=chartStage T.dom) (U:=T.dom) (x:=fun i => C T.dom (p.val i))
    (by intro q h; obtain ⟨y,rfl⟩ := h; exact p.property)).comp
      (project (chartStage T.dom) T.shape)

theorem collapse_eval (T : Test) (p : Point T.dom) (x : T.alg.ring) (y : Point T.dom) :
    eval y ((collapse T p).hom x) = value T.shape p x :=
  (chartStage T.dom).reduce (U:=T.dom) (x:=fun i => C T.dom (p.val i))
    (by intro q h; obtain ⟨z,rfl⟩ := h; exact p.property) (eval y) ⟨y,rfl⟩
    ((project (chartStage T.dom) T.shape).hom x)

theorem empty_iff (X : Space.{u}) (x : X.obj A) :
    (bottom X).test x ↔ ∀ (T : Test) (_ : Arrow A T.alg), IsEmpty (Point T.dom) := by
  refine ⟨fun h T φ => ⟨fun p => ?_⟩,fun h T φ p => ((h T φ).false p).elim⟩
  obtain ⟨_,_,_,m⟩ := h T φ p
  exact m

theorem neg_zero_unit (x : R.obj A) : (negation zeroP).test x ↔ IsUnit x := by
  constructor
  · intro h
    apply (unit_test x).mpr
    intro T φ p e
    let W : Test := ⟨T.dim,T.dom,[]⟩
    let ψ : Arrow A W.alg := (collapse T p).comp φ
    have k : read W ψ x = 0 := by
      change x.val W ((collapse T p).comp φ) = _
      erw [← x.natural T W]
      apply GR.Smooth.ext
      intro y
      exact (collapse_eval T p (read T φ x) y).trans e
    have z : subst ψ x = 0 := by rw [at_test x W,k,map_zero]
    exact ((empty_iff _ _).mp (h _ ψ z) W (Arrow.id _)).false p
  · intro h B φ z
    apply (empty_iff _ _).mpr
    intro T ψ
    refine ⟨fun p => ?_⟩
    have u := (unit_test _).mp (h.map (subst φ)) T ψ p
    exact u ((congrArg (observe T ψ p) z).trans (map_zero _))

theorem nontrivial (A : Stage) : (negation zeroP).test (1 : R.obj A) :=
  (neg_zero_unit _).mpr isUnit_one

def firstUnit : Predicate (product R R) where
  test p := IsUnit p.1
  stable φ _ h := h.map (subst φ)

def secondUnit : Predicate (product R R) where
  test p := IsUnit p.2
  stable φ _ h := h.map (subst φ)

theorem local_ring (x y : R.obj A) (h : IsUnit (x+y)) :
    (disj firstUnit secondUnit).test (x,y) := by
  intro T φ p
  have e := (unit_test _).mp h T φ p
  rw [map_add] at e
  by_cases k : observe T φ p x = 0
  · rw [k,zero_add] at e
    obtain ⟨V,i,m,u⟩ := unit_near T φ y p e
    exact ⟨V,i,m,.inr u⟩
  · obtain ⟨V,i,m,u⟩ := unit_near T φ x p k
    exact ⟨V,i,m,.inl u⟩

theorem local_alternative (x : R.obj A) :
    (disj firstUnit secondUnit).test (x,1-x) :=
  local_ring _ _ (by rw [add_sub_cancel]; exact isUnit_one)

end GR.Synthetic.Formal
