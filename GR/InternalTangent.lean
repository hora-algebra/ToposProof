import GR.Context

/-!
# Internal paths and dual extension

For every space X we exhibit a natural isomorphism X^D(A) ≅ X(A[ε]).
For the smooth line this identifies the entire internal function space
with two scalar coefficients. Neither a test at real points alone nor
a pointwise choice of slopes suffices.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth TrivSqZeroExt
open scoped DualNumber

universe u v w
variable {A B C : Stage} {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}

structure Iso (X : Space.{u}) (Y : Space.{v}) where
  component (A : Stage) : X.obj A ≃ Y.obj A
  natural {A B : Stage} (φ : Arrow A B) (x : X.obj A) :
    Y.map φ (component A x) = component B (X.map φ x)

def Iso.hom (e : Iso X Y) : Morph X Y := ⟨e.component _, e.natural⟩

theorem Iso.backwards (e : Iso X Y) (φ : Arrow A B) (y : Y.obj A) :
    X.map φ ((e.component A).symm y) = (e.component B).symm (Y.map φ y) := by
  apply (e.component B).injective
  rw [← e.natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def Iso.inv (e : Iso X Y) : Morph Y X where
  app {A} := (e.component A).symm
  natural := e.backwards

def Iso.trans (e : Iso X Y) (f : Iso Y Z) : Iso X Z where
  component A := (e.component A).trans (f.component A)
  natural φ x := by simp only [Equiv.trans_apply, f.natural, e.natural]

abbrev T (X : Space.{u}) : Space.{u} where
  obj A := X.obj A.tangent
  map φ := X.map φ.tangent
  identity := by intro A x; rw [Arrow.tangent_id, X.identity]
  composition f g x := by rw [Arrow.tangent_comp, X.composition]

def T.map (f : Morph X Y) : Morph (T X) (T Y) where
  app := f.app
  natural φ x := f.natural φ.tangent x

def T.projection (X : Space.{u}) : Morph (T X) X where
  app {A} := X.map (reduceBase A)
  natural {A B} φ x := by
    change X.map φ (X.map (reduceBase A) x) =
      X.map (reduceBase B) (X.map φ.tangent x)
    rw [← X.composition, ← X.composition]
    refine congrArg (fun f => X.map f x) (Arrow.ext fun z => ?_)
    change φ.hom z.fst = (φ.tangent.hom z).fst
    rw [Arrow.tangent_apply]
    rfl

theorem evaluate_comp (φ : Arrow A B) (ψ : Arrow B C) (t : Inf B) :
    ψ.comp (φ.evaluate t) = (ψ.comp φ).evaluate (Inf.map ψ t) := by
  apply Arrow.ext
  intro z
  change ψ.hom (φ.hom z.fst + t.val * φ.hom z.snd) =
    ψ.hom (φ.hom z.fst) + ψ.hom t.val * ψ.hom (φ.hom z.snd)
  rw [map_add, map_mul]

def decodePath (X : Space.{u}) (A : Stage) : Family D X A ≃ X.obj A.tangent where
  toFun f := f.app (includeBase A) (genericInf A)
  invFun x := {
    app φ t := X.map (φ.evaluate t) x
    natural φ ψ t := by rw [← X.composition, evaluate_comp] }
  left_inv f := by
    apply Family.ext
    intro B φ t
    have e := f.natural (includeBase A) (φ.evaluate t) (genericInf A)
    rw [Arrow.evaluate_base, show D.map (φ.evaluate t) (genericInf A) = t from
      Subtype.ext (φ.evaluate_eps t)] at e
    exact e
  right_inv x := by
    have e : (includeBase A).evaluate (genericInf A) = Arrow.id A.tangent :=
      Arrow.eta (Arrow.id A.tangent)
    change X.map ((includeBase A).evaluate (genericInf A)) x = x
    rw [e, X.identity]

def tangentPaths (X : Space.{u}) : Iso (exponential D X) (T X) where
  component := decodePath X
  natural {A B} φ f := by
    have e := f.natural (includeBase A) φ.tangent (genericInf A)
    have g : D.map φ.tangent (genericInf A) = genericInf B := by
      apply Subtype.ext
      change φ.tangent.hom ε = (ε : B.ring[ε])
      rw [Arrow.tangent_apply]
      exact TrivSqZeroExt.ext (map_zero _) (map_one _)
    rw [g, show φ.tangent.comp (includeBase A) = (includeBase B).comp φ from
      Arrow.evaluate_base _ _] at e
    exact e

def splitLine : Iso (T Line) (product Line Line) where
  component _ := {
    toFun x := (x.fst, x.snd)
    invFun x := (x.1,x.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  natural φ x := by
    change (φ.hom x.fst, φ.hom x.snd) = ((φ.tangent.hom x).fst,(φ.tangent.hom x).snd)
    rw [Arrow.tangent_apply]
    rfl

/-- Kock–Lawvere as an isomorphism in the category of spaces. -/
def KL : Iso (exponential D Line) (product Line Line) :=
  (tangentPaths Line).trans splitLine

theorem kock_lawvere (F : Family D Line A) :
    ∃! p : A.ring × A.ring, ∀ (B : Stage) (φ : Arrow A B) (t : Inf B),
      F.app φ t = φ.hom p.1 + t.val * φ.hom p.2 := by
  let z := decodePath Line A F
  refine ⟨(z.fst, z.snd), ?_, ?_⟩
  · intro B φ t
    exact (congrArg (fun H : Family D Line A => H.app φ t)
      ((decodePath Line A).symm_apply_apply F)).symm
  · intro p h
    have e : z = inl p.1 + (ε : A.ring[ε]) * inl p.2 := h A.tangent (includeBase A) (genericInf A)
    change p = (z.fst, z.snd)
    rw [e]
    simp

end GR.Synthetic
