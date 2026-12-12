import GR.SyntheticScalar
import GR.TangentSum

/-!
# Vector fields as sections of the path projection

The differential operator of a field takes the linear coefficient of
the scalar on that path. The Leibniz rule and naturality hold for every
space. Smooth chart fields are exactly tuples of smooth scalars.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth TrivSqZeroExt
open scoped DualNumber

universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage}

structure VectorField (X : Space.{u}) where
  sectionMap : Morph X (T X)
  foot {A : Stage} (x : X.obj A) : (T.projection X).app (sectionMap.app x) = x

namespace VectorField
variable (v : VectorField X)

@[ext] theorem ext {v w : VectorField X}
    (h : ∀ (A : Stage) (x : X.obj A), v.sectionMap.app x = w.sectionMap.app x) : v = w := by
  cases v
  cases w
  congr
  exact Morph.ext h

def value (x : X.obj A) : Fan.TangentAt X x := ⟨v.sectionMap.app x, v.foot x⟩

def operate (f : Scalar X) : Scalar X := by
  refine ⟨fun A x => (f.val A.tangent (v.sectionMap.app x)).snd, ?_⟩
  intro A B φ x
  have e := f.property _ _ φ.tangent (v.sectionMap.app x)
  rw [φ.tangent_apply] at e
  change _ = f.val B.tangent ((T X).map φ (v.sectionMap.app x)) at e
  rw [v.sectionMap.natural] at e
  exact congrArg snd e

theorem constant_term (f : Scalar X) (x : X.obj A) :
    (f.val A.tangent (v.sectionMap.app x)).fst = f.val A x := by
  have e := f.property _ _ (reduceBase A) (v.sectionMap.app x)
  change _ = f.val A ((T.projection X).app (v.sectionMap.app x)) at e
  rw [v.foot] at e
  exact e

theorem add (f g : Scalar X) :
    v.operate (f + g) = v.operate f + v.operate g := rfl

theorem mul (f g : Scalar X) :
    v.operate (f * g) = v.operate f * g + f * v.operate g := by
  apply Subtype.ext
  funext A x
  let a := f.val A.tangent (v.sectionMap.app x)
  let b := g.val A.tangent (v.sectionMap.app x)
  change (a*b).snd = a.snd * g.val A x + f.val A x * b.snd
  rw [← v.constant_term g x, ← v.constant_term f x]
  rw [DualNumber.snd_mul]
  unfold a b
  ring

def Related (w : VectorField Y) (F : Morph X Y) : Prop :=
  ∀ {A : Stage} (x : X.obj A), (T.map F).app (v.sectionMap.app x) =
    w.sectionMap.app (F.app x)

theorem natural {w : VectorField Y} {F : Morph X Y} (h : v.Related w F) (f : Scalar Y) :
    v.operate (restrict F f) = restrict F (w.operate f) := by
  apply Subtype.ext
  funext A x
  exact congrArg (fun y => (f.val A.tangent y).snd) (h x)

variable {I : Type} [Fintype I] {U : Domain I}

def components (U : Domain I) : VectorField (openSpace U) ≃ (I → Functions U) where
  toFun z i := ⟨fun _ x => ((z.sectionMap.app x).val i).snd, by
    intro A B φ x
    have e := z.sectionMap.natural φ x
    exact (congrArg snd (φ.tangent_apply ((z.sectionMap.app x).val i))).symm.trans
      (congrArg (fun y => (y.val i).snd) e)⟩
  invFun a := {
    sectionMap := {
      app x := liftPoint x (fun i => (a i).val _ x)
      natural := by
        intro A B φ x
        apply Subtype.ext
        funext i
        refine (φ.tangent_apply _).trans ?_
        exact TrivSqZeroExt.ext rfl ((a i).property _ _ φ x) }
    foot _ := rfl }
  left_inv z := by
    apply ext
    intro A x
    exact congrArg Subtype.val ((Fan.coords x).symm_apply_apply (z.value x))
  right_inv _ := rfl

def smoothFields (U : Domain I) : VectorField (openSpace U) ≃ (I → Fn U) :=
  (components U).trans (Equiv.piCongrRight fun _ => (smoothEquiv U).symm.toEquiv)

theorem component_operate (z : VectorField (openSpace U)) (i : I) :
    z.operate (smoothEquiv U (coord U i)) = components U z i := by
  apply Subtype.ext
  funext A x
  exact congrArg snd (A.tangent.projections (z.sectionMap.app x).property i)

theorem by_action {z w : VectorField (openSpace U)}
    (h : ∀ f : Functions U, z.operate f = w.operate f) : z = w := by
  apply (components U).injective
  funext i
  rw [← component_operate, ← component_operate, h]

variable [DecidableEq I]

theorem directional (a : I → Functions U) (f : Functions U) :
    ((components U).symm a).operate f = ∑ i, a i * diff i f := by
  obtain ⟨g,rfl⟩ := (smoothEquiv U).surjective f
  apply Subtype.ext
  funext A x
  change slope (realize g) x (fun i => (a i).val A x) =
    character (X:=openSpace U) x (∑ i, a i * diff i (smoothEquiv U g))
  rw [slope_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, diff_eq]
  rfl

theorem coordinates (z : VectorField (openSpace U)) (f : Functions U) :
    z.operate f = ∑ i, components U z i * diff i f := by
  rw [← directional, Equiv.symm_apply_apply]

end VectorField
end GR.Synthetic
