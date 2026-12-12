import GR.InternalTangent
import GR.LoopCurvature

/-!
# Fullness on smooth opens

The represented chart has exactly the ordinary smooth maps as its maps into
other charts. We identify ordinary maps by their values on the domain,
since an ambient extension outside that domain carries no geometric data.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth TrivSqZeroExt
open scoped DualNumber

variable {A B : Stage} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {U : Domain I} {V : Domain J} {W : Domain K}

def chartIso (U : Domain I) : Iso (representable (chartStage U)) (openSpace U) where
  component := represent U
  natural _ _ := rfl

def genericPoint (U : Domain I) : Pt U (chartStage U) := ⟨coord U, generic U⟩

theorem reindex_generic (x : Pt U A) :
    (openSpace U).map (classify x.property) (genericPoint U) = x :=
  (represent U A).apply_symm_apply x

universe u

/-- A map with source an open domain is recovered from its generic value. -/
def sections (U : Domain I) (X : Space.{u}) :
    Morph (openSpace U) X ≃ X.obj (chartStage U) where
  toFun f := f.app (genericPoint U)
  invFun a := {
    app x := X.map (classify x.property) a
    natural φ x := by
      rw [← X.composition]
      refine congrArg (fun f => X.map f a) (Arrow.ext fun g => ?_)
      exact φ.natural x.property g }
  left_inv f := by
    apply Morph.ext
    intro A x
    have h := f.natural (classify x.property) (genericPoint U)
    rw [reindex_generic] at h
    exact h
  right_inv a := by
    have e : classify (generic U) = Arrow.id (chartStage U) := Arrow.ext fun f => act_generic f
    change X.map (classify (generic U)) a = _
    rw [e, X.identity]

/-- Contravariant comparison of the scalar algebras. -/
def smoothScalars (U : Domain I) : Morph (openSpace U) Line ≃ Fn U := sections U Line

def realize (f : Fn U) : Morph (openSpace U) Line := (smoothScalars U).symm f

theorem realize_app (f : Fn U) (x : Pt U A) : (realize f).app x = A.act x.property f := rfl

def realizeMap (F : Map U V) : Morph (openSpace U) (openSpace V) where
  app {A} x := ⟨_, A.maps x.property F⟩
  natural φ x := Subtype.ext (funext fun j => φ.natural x.property (F.pullback (coord V j)))

theorem realizeMap_apply (F : Map U V) (x : Pt U A) (j : J) :
    ((realizeMap F).app x).val j = A.act x.property (F.pullback (coord V j)) := rfl

theorem realize_pull (F : Map U V) (f : Fn V) :
    (realize f).comp (realizeMap F) = realize (F.pullback f) :=
  Morph.ext fun A x => (A.subst x.property F (A.maps x.property F) f).symm

theorem realize_comp (F : Map U V) (G : Map V W) :
    (realizeMap G).comp (realizeMap F) = realizeMap (G.comp F) := by
  apply Morph.ext
  intro A x
  apply Subtype.ext
  funext k
  change A.act (A.maps x.property F) (G.pullback (coord W k)) =
    A.act x.property ((G.comp F).pullback (coord W k))
  rw [← A.subst x.property F, F.pull_comp]

theorem full (f : Morph (openSpace U) (openSpace V)) :
    ∃ F : Map U V, realizeMap F = f := by
  let y := f.app (genericPoint U)
  refine ⟨asMap y.property, (sections U (openSpace V)).injective ?_⟩
  apply Subtype.ext
  funext j
  change (chartStage U).act (generic U) ((asMap y.property).pullback (coord V j)) = y.val j
  rw [act_generic, asMap_coord]

theorem faithful (F G : Map U V) :
    realizeMap F = realizeMap G ↔ ∀ x : Point U, F.atPt x = G.atPt x := by
  constructor
  · intro e x
    apply Subtype.ext
    funext j
    have q := congrArg (fun f : Morph (openSpace U) (openSpace V) =>
      Smooth.eval x ((f.app (genericPoint U)).val j)) e
    change eval x ((chartStage U).act (generic U) (F.pullback (coord V j))) =
      eval x ((chartStage U).act (generic U) (G.pullback (coord V j))) at q
    rw [act_generic, act_generic, F.pull_apply, G.pull_apply] at q
    exact q
  · intro e
    apply Morph.ext
    intro A x
    apply Subtype.ext
    funext j
    rw [realizeMap_apply, realizeMap_apply]
    refine congrArg (A.act x.property) (GR.Smooth.ext fun y => ?_)
    rw [Map.pull_apply, Map.pull_apply, e]

abbrev vectors (I : Type) : Space where
  obj A := I → A.ring
  map φ v i := φ.hom (v i)
  identity _ := rfl
  composition _ _ _ := rfl

def chartTangent (U : Domain I) : Iso (T (openSpace U)) (product (openSpace U) (vectors I)) where
  component A := {
    toFun x := (⟨_,Stage.foot x.property⟩, fun i => (x.val i).snd)
    invFun y := ⟨fun i => (y.1.val i, y.2 i), Stage.over y.1.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  natural {A B} φ x := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact (congrArg fst (φ.tangent_apply (x.val i))).symm
    · funext i
      exact (congrArg snd (φ.tangent_apply (x.val i))).symm

def liftPoint (x : Pt U A) (v : I → A.ring) : Pt U A.tangent :=
  (chartTangent U |>.component A).symm (x,v)

/-- Define differentiation entirely by taking the coefficient of a path. -/
def slope (f : Morph (openSpace U) Line) (x : Pt U A) (v : I → A.ring) : A.ring :=
  (f.app (liftPoint x v)).snd

variable [dec : DecidableEq I]

theorem slope_eq (f : Fn U) (x : Pt U A) (v : I → A.ring) :
    slope (realize f) x v = ∑ i, v i * A.act x.property (d i f) := by
  have eq : dec = Classical.typeDecidableEq I := Subsingleton.elim _ _
  rw [eq]
  rfl

theorem synthetic_derivative (f : Fn U) (x : Pt U A) (i : I) :
    slope (realize f) x (axis i) = (realize (d i f)).app x := by
  rw [slope_eq, realize_app]
  simp [axis, ite_mul]

theorem tangent_map (F : Map U V) (x : Pt U A) (v : I → A.ring) :
    (realizeMap F).app (liftPoint x v) =
      liftPoint ((realizeMap F).app x) (fun j => ∑ i, v i * A.act x.property (F.jac j i)) := by
  apply Subtype.ext
  funext j
  apply TrivSqZeroExt.ext
  · rfl
  · exact slope_eq (F.pullback (coord V j)) x v

end GR.Synthetic
