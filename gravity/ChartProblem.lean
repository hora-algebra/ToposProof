import gravity.FamilySyntax
import metatheory.BaseChange
import metatheory.Gluing

/-! The solution object for a fixed coordinate space, in any elementary
topos. The prescribed fields, metric and observer can depend on an
arbitrary parameter. A separate internal theorem determines the auxiliaries. -/
namespace ToposProof.Gravity.ChartProblem
open Base Model Koszul
universe u v
variable {E : Base.{u,v}} [Topos E] {M : Model E} {U V : E.Obj}

/-- The frame operations are held fixed. Their laws are among the
conjuncts of the open formula. -/
def frame (ρ : M.Env ctx E.one) (s : E.Hom E.one (M.obj total))
    (e : E.Hom E.one (M.obj axes)) : M.Env fixed E.one :=
  (ρ.cons s).cons e

section
variable (σ : M.Env fixed E.one)

abbrev problem : E.Pred (E.prod (M.obj datum) (M.obj state)) :=
  Family.interpret σ solution

abbrev Sol := Family.object (problem σ)
abbrev projection : E.Hom (Sol σ) (M.obj datum) := Family.data (problem σ)
abbrev pair : E.Hom (Sol σ) (M.obj state) := Family.fields (problem σ)

variable (d : E.Hom U (M.obj datum)) (m : E.Hom U (M.obj state))

def Satisfies : Prop := Holds (eval solution (Family.assign σ d m))
def Exhibits (a : E.Hom U (M.obj aux)) : Prop :=
  Holds (eval full ((Family.assign σ d m).cons a))

theorem represents :
    Satisfies σ d m ↔ ∃ z : E.Hom U (Sol σ),
      z ≫ₜ projection σ = d ∧ z ≫ₜ pair σ = m ∧
      ∀ w : E.Hom U (Sol σ), w ≫ₜ projection σ = d → w ≫ₜ pair σ = m → w = z :=
  Family.represents σ solution d m

theorem read : Satisfies σ d m ↔ Family.Valid (problem σ) d m := by
  rw [Family.Valid, problem, Family.application]
  rfl

theorem change (s : E.Hom V U) :
    s ≫ₜ eval solution (Family.assign σ d m) =
      eval solution (Family.assign σ (s ≫ₜ d) (s ≫ₜ m)) :=
  Family.substitute σ solution d m s

theorem pull (s : E.Hom V U) (h : Satisfies σ d m) :
    Satisfies σ (s ≫ₜ d) (s ≫ₜ m) :=
  (read σ _ _).mpr (Family.restrict _ s ((read σ _ _).mp h))

theorem pullback (i : E.Hom U (M.obj datum)) :
    ∃ k : E.Hom (Family.object (Family.along (problem σ) i)) (Sol σ),
      k ≫ₜ pair σ = Family.fields (Family.along (problem σ) i) ∧
      Family.IsPullback (problem σ) i k :=
  Family.pullback _ _

theorem gluing (s : E.Hom V U) (epi : Epi s) (f : E.Hom V (M.obj state))
    (matchOnOverlap : Family.Matching s f) (h : Satisfies σ (s ≫ₜ d) f) :
    ∃ z : E.Hom U (Sol σ), z ≫ₜ projection σ = d ∧ s ≫ₜ z ≫ₜ pair σ = f ∧
      ∀ w : E.Hom U (Sol σ), w ≫ₜ projection σ = d → s ≫ₜ w ≫ₜ pair σ = f → w = z :=
  Family.glue_solution s f _ d epi matchOnOverlap ((read σ _ _).mp h)
end

variable (ρ : M.Env ctx E.one) (s : E.Hom E.one (M.obj total))
  (e : E.Hom E.one (M.obj axes)) (d : E.Hom U (M.obj datum)) (m : E.Hom U (M.obj state))

/-- Only the witness for the geometric fields descends by uniqueness.
The observer is part of the unknown, with no global selection rule. -/
theorem determined (h : Holds (eval uniqueness ρ)) :
    Satisfies (frame ρ s e) d m ↔
      ∃ a : E.Hom U (M.obj aux), Exhibits (frame ρ s e) d m a ∧
        ∀ {W} (k : E.Hom W U) (b : E.Hom W (M.obj aux)),
          Exhibits (frame ρ s e) (k ≫ₜ d) (k ≫ₜ m) b → b = k ≫ₜ a := by
  have law : Holds (eval (Functional.singleValued full) (Family.assign (frame ρ s e) d m)) :=
    all_here (all_at.mp (all_here (all_here h s) e) (E.bang U) d) m
  refine (Functional.section_iff law).trans ?_
  refine exists_congr fun a => and_congr Iff.rfl ?_
  unfold Exhibits
  simp only [Family.assign_pull]

#print axioms represents
#print axioms change
#print axioms pullback
#print axioms gluing
#print axioms determined
end ToposProof.Gravity.ChartProblem
