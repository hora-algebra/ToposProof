import GR.FullCharts

/-!
# Calculus with smooth infinitesimal paths

The scalar ring consists of all morphisms into the line. On opens the
coordinate derivative is defined by evaluation at a generic D-path.
Commutativity of derivatives follows by the proved comparison. No choice
of an ambient extension of a real function enters the internal definition.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth TrivSqZeroExt
open scoped DualNumber

universe u
variable {A B : Stage} {I J : Type} [Fintype I] [Fintype J]
  {U : Domain I} {V : Domain J}

def scalars (X : Space.{u}) : Subring ((A : Stage) → X.obj A → A.ring) where
  carrier := {f | ∀ (A B : Stage) (φ : Arrow A B) (x : X.obj A),
    φ.hom (f A x) = f B (X.map φ x)}
  zero_mem' := fun _ _ φ _ => map_zero φ.hom
  one_mem' := fun _ _ φ _ => map_one φ.hom
  neg_mem' := fun {_} hf _ _ φ x => (map_neg φ.hom _).trans (congrArg Neg.neg (hf _ _ φ x))
  add_mem' := fun {_ _} hf hg _ _ φ x =>
    (map_add φ.hom _ _).trans (congrArg₂ (· + ·) (hf _ _ φ x) (hg _ _ φ x))
  mul_mem' := fun {_ _} hf hg _ _ φ x =>
    (map_mul φ.hom _ _).trans (congrArg₂ (· * ·) (hf _ _ φ x) (hg _ _ φ x))

abbrev Scalar (X : Space.{u}) := ↥(scalars X)
abbrev Functions (U : Domain I) := Scalar (openSpace U)

variable {X : Space.{u}}

def character (x : X.obj A) : Scalar X →+* A.ring where
  toFun f := f.val A x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def scalarMaps (X : Space.{u}) : Scalar X ≃ Morph X Line where
  toFun f := ⟨fun {A} => f.val A, fun φ x => f.property _ _ φ x⟩
  invFun f := ⟨fun _ => f.app, fun _ _ φ x => f.natural φ x⟩
  left_inv _ := rfl
  right_inv _ := rfl

def smoothEquiv (U : Domain I) : Fn U ≃+* Functions U where
  toEquiv := (smoothScalars U).symm.trans (scalarMaps (openSpace U)).symm
  map_mul' f g := Subtype.ext <| funext fun A => funext fun x =>
    map_mul (A.act x.property) f g
  map_add' f g := Subtype.ext <| funext fun A => funext fun x =>
    map_add (A.act x.property) f g

theorem smooth_eval (f : Fn U) (x : Pt U A) :
    (smoothEquiv U f).val A x = A.act x.property f := rfl

theorem generic_read (f : Functions U) :
    (smoothEquiv U).symm f = f.val (chartStage U) (genericPoint U) := rfl

def restrict {Y : Space} (F : Morph Y X) : Scalar X →+* Scalar Y where
  toFun f := ⟨fun _ x => f.val _ (F.app x), fun _ _ φ x => by
    rw [f.property _ _ φ (F.app x), F.natural]⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem restrict_smooth (F : Map U V) (f : Fn V) :
    restrict (realizeMap F) (smoothEquiv V f) = smoothEquiv U (F.pullback f) :=
  Subtype.ext <| funext fun A => funext fun x =>
    (A.subst x.property F (A.maps x.property F) f).symm

variable [DecidableEq I]

def diff (i : I) (f : Functions U) : Functions U := by
  refine ⟨fun A x => (f.val A.tangent (liftPoint x (axis i))).snd, ?_⟩
  intro A B φ x
  have translate : (openSpace U).map φ.tangent (liftPoint x (axis i)) =
      liftPoint ((openSpace U).map φ x) (axis i) := by
    apply Subtype.ext
    funext j
    refine (φ.tangent_apply _).trans ?_
    apply TrivSqZeroExt.ext
    · rfl
    · change φ.hom (axis i j) = axis i j
      unfold axis
      split
      · exact map_one _
      · exact map_zero _
  have h := f.property _ _ φ.tangent (liftPoint x (axis i))
  rw [φ.tangent_apply, translate] at h
  exact congrArg snd h

theorem diff_eq (f : Fn U) (i : I) :
    diff i (smoothEquiv U f) = smoothEquiv U (d i f) :=
  Subtype.ext <| funext fun _ => funext fun x => synthetic_derivative f x i

theorem diff_partial : Partial (diff (U:=U)) where
  add i F G := by
    obtain ⟨f,rfl⟩ := (smoothEquiv U).surjective F
    obtain ⟨g,rfl⟩ := (smoothEquiv U).surjective G
    rw [← map_add, diff_eq, partials.add, map_add, diff_eq, diff_eq]
  mul i F G := by
    obtain ⟨f,rfl⟩ := (smoothEquiv U).surjective F
    obtain ⟨g,rfl⟩ := (smoothEquiv U).surjective G
    rw [← map_mul, diff_eq, partials.mul, map_add, map_mul, map_mul, diff_eq, diff_eq]
  comm i j F := by
    obtain ⟨f,rfl⟩ := (smoothEquiv U).surjective F
    rw [diff_eq, diff_eq, diff_eq, diff_eq, partials.comm]

abbrev patch (U : Domain I) : Patch I := ⟨Functions U, diff, diff_partial⟩

end GR.Synthetic
