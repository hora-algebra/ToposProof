import GR.PathMetric

/-!
# The two directions of a double path

The flip exchanging the two parameters of D × D is obtained from the
universal property of the dual extension. Its action is available on
every space, and commutes with all maps and changes of stage.
-/
noncomputable section
namespace GR.Synthetic
open Fan TrivSqZeroExt
open scoped DualNumber
universe u v
variable {A B : Stage} {X : Space.{u}} {Y : Space.{v}}

def swapAxes (A : Stage) : Arrow A.tangent.tangent A.tangent.tangent :=
  (includeBase A).tangent.evaluate (Inf.map (includeBase A.tangent) (genericInf A))

def dualPair {R : Type*} [CommRing R] (a b : R) : R[ε] := (a,b)

theorem dp_fst {R : Type*} [CommRing R] (a b : R) : (dualPair a b).fst = a := rfl
theorem dp_snd {R : Type*} [CommRing R] (a b : R) : (dualPair a b).snd = b := rfl

theorem tangent_dp (φ : Arrow A B) (z : A.ring[ε]) :
    φ.tangent.hom z = dualPair (φ.hom z.fst) (φ.hom z.snd) := φ.tangent_apply z

theorem swap_apply (z : A.ring[ε][ε]) :
    (swapAxes A).hom z = dualPair (dualPair z.fst.fst z.snd.fst) (dualPair z.fst.snd z.snd.snd) := by
  change (includeBase A).tangent.hom z.fst +
    inl (ε : A.ring[ε]) * (includeBase A).tangent.hom z.snd = _
  rw [tangent_dp, tangent_dp]
  change dualPair (inl z.fst.fst) (inl z.fst.snd) +
    (inl (ε : A.ring[ε]) : A.ring[ε][ε]) * dualPair (inl z.snd.fst) (inl z.snd.snd) = _
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [dp_fst,dp_snd]

theorem swap_twice (A : Stage) :
    (swapAxes A).comp (swapAxes A) = Arrow.id A.tangent.tangent := by
  apply Arrow.ext
  intro z
  change (swapAxes A).hom ((swapAxes A).hom z) = z
  rw [swap_apply, swap_apply]
  rfl

theorem swap_natural (φ : Arrow A B) :
    φ.tangent.tangent.comp (swapAxes A) = (swapAxes B).comp φ.tangent.tangent := by
  apply Arrow.ext
  intro z
  change φ.tangent.tangent.hom ((swapAxes A).hom z) = (swapAxes B).hom (φ.tangent.tangent.hom z)
  erw [swap_apply (A:=A), swap_apply (A:=B), tangent_dp φ.tangent, tangent_dp φ.tangent]
  simp only [dp_fst, dp_snd]
  erw [tangent_dp φ, tangent_dp φ, tangent_dp φ, tangent_dp φ]
  rfl

def flip (X : Space.{u}) : Morph (T (T X)) (T (T X)) where
  app {A} := X.map (swapAxes A)
  natural φ z := by
    change X.map φ.tangent.tangent (X.map (swapAxes _) z) =
      X.map (swapAxes _) (X.map φ.tangent.tangent z)
    rw [← X.composition, ← X.composition, swap_natural]

def row (X : Space.{u}) : Morph (T (T X)) (T X) := T.map (T.projection X)
def col (X : Space.{u}) : Morph (T (T X)) (T X) := T.projection (T X)

theorem row_flip (z : (T (T X)).obj A) : (row X).app ((flip X).app z) = (col X).app z := by
  change X.map (reduceBase A.tangent) (X.map (swapAxes A) z) = X.map (reduceBase A).tangent z
  rw [← X.composition]
  refine congrArg (fun φ => X.map φ z) (Arrow.ext fun a => ?_)
  change ((swapAxes A).hom a).fst = (reduceBase A).tangent.hom a
  rw [swap_apply,Arrow.tangent_apply]
  rfl

theorem col_flip (z : (T (T X)).obj A) : (col X).app ((flip X).app z) = (row X).app z := by
  rw [← row_flip]
  change X.map (reduceBase A.tangent) (X.map (swapAxes A) (X.map (swapAxes A) z)) = _
  rw [← X.composition (swapAxes A) (swapAxes A),swap_twice,X.identity]
  rfl

def center (X : Space.{u}) : Morph (T (T X)) X := (T.projection X).comp (row X)

theorem same_center (z : (T (T X)).obj A) :
    (center X).app z = (T.projection X).app ((col X).app z) := by
  change X.map (reduceBase A) (X.map (reduceBase A.tangent) z) =
    X.map (reduceBase A) (X.map (reduceBase A).tangent z)
  rw [← X.composition, ← X.composition]
  refine congrArg (fun φ => X.map φ z) (Arrow.ext fun a => ?_)
  change a.fst.fst = ((reduceBase A).tangent.hom a).fst
  rw [Arrow.tangent_apply]
  rfl

variable {x : X.obj A} {a b : TangentAt X x}

structure Square {X : Space.{u}} {A : Stage} {x : X.obj A} (a b : TangentAt X x) where
  point : X.obj A.tangent.tangent
  horizontal : (row X).app point = a.val
  vertical : (col X).app point = b.val

namespace Square

def transpose (z : Square a b) : Square b a :=
  ⟨(flip X).app z.point,(row_flip _).trans z.vertical,(col_flip _).trans z.horizontal⟩

def through (z : Square a b) (f : Morph X Y) : Square (push f a) (push f b) :=
  ⟨f.app z.point, (f.natural (reduceBase A.tangent) _).trans (congrArg f.app z.horizontal),
    (f.natural (reduceBase A).tangent _).trans (congrArg f.app z.vertical)⟩

def leg (z : Square a b) : TangentAt X a.val := ⟨z.point,z.horizontal⟩

theorem origin (z : Square a b) : (center X).app z.point = x :=
  (congrArg (T.projection X).app z.horizontal).trans a.property

end Square

def HasSquares (X : Space.{u}) : Prop :=
  ∀ {A : Stage} (x : X.obj A) (a b : TangentAt X x), Nonempty (Square a b)

end GR.Synthetic
