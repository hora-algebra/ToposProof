import GR.TensorTransform
import GR.TensorDescent
import GR.GluedFields

/-!
# Bilinear functions of paths are exactly the matching rank-two tensors

Both directions of the correspondence are explicit. A tensor can act on
two global sections, or on any two paths based at one generalized point.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth Fan
open scoped ContDiff _root_.Manifold
universe u

abbrev Bilinear (X : Space.{u}) := Tensor X Bool

namespace Bilinear
variable {X : Space.{u}} {A : Stage} {x : X.obj A}

def value (g : Bilinear X) (v w : TangentAt X x) : A.ring :=
  g.val.val A (.of x (Tensor.two v w))

theorem value_pull {Y : Space} (h : Fans Y) (f : Morph X Y) (g : Bilinear Y)
    (v w : TangentAt X x) :
    value (Tensor.pull h f g) v w = value g (push f v) (push f w) := by
  change g.val.val A (PathTuple.along f (.of x (Tensor.two v w))) = _
  rw [PathTuple.along_of]
  exact congrArg (fun a => g.val.val A (PathTuple.of (f.app x) a))
    (funext fun k => by cases k <;> rfl)

variable {I : Type} [Fintype I] [DecidableEq I] {U : Domain I}

theorem components (g : Bilinear (openSpace U)) (x : Pt U A)
    (v w : TangentAt (openSpace U) x) :
    value g v w =
      ∑ i, ∑ j, coords x v i * coords x w j * (Tensor.matrix U g i j).val A x := by
  have e : Tensor.frameAt x (Tensor.two (coords x v) (coords x w)) = .of x (Tensor.two v w) := by
    refine PathTuple.ext ?_ ?_
    · rfl
    intro k
    cases k
    · exact congrArg Subtype.val ((coords x).symm_apply_apply w)
    · exact congrArg Subtype.val ((coords x).symm_apply_apply v)
  have h := Tensor.matrix_apply (Tensor.matrix U g) x (coords x v) (coords x w)
  rw [Equiv.symm_apply_apply, e] at h
  exact h

end Bilinear

namespace Spacetime
open GR.Smooth.Manifold
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {A : Stage}

def matrices (f : ∀ p : M, Bilinear (chartSpace I p)) (p : M) :=
  Tensor.matrix (Smooth.Manifold.patch I p) (f p)

theorem consistent_iff (f : ∀ p : M, Bilinear (chartSpace I p)) :
    Consistent f ↔ ∀ e : M × M,
      GR.pull ((atlas I M).left e).f ((atlas I M).left e).J (matrices f e.1) =
      GR.pull ((atlas I M).right e).f ((atlas I M).right e).J (matrices f e.2) := by
  have step (p q : M) :
      Tensor.pull (Tensor.chart_fans _) (leg I p q) (f p) =
        Tensor.pull (Tensor.chart_fans _) (other I p q) (f q) ↔
      GR.pull ((atlas I M).left (p,q)).f ((atlas I M).left (p,q)).J (matrices f p) =
        GR.pull ((atlas I M).right (p,q)).f ((atlas I M).right (p,q)).J (matrices f q) := by
    erw [← (Tensor.matrix (common I p q)).injective.eq_iff,
      Tensor.matrix_pull _ _ (left_subst I p q), Tensor.matrix_pull _ _ (right_subst I p q)]
    rfl
  exact ⟨fun h e => (step e.1 e.2).mp (h _ _), fun h p q => (step p q).mpr (h (p,q))⟩

variable (I M)

def matrixEquiv :
    {f : ∀ p : M, Bilinear (chartSpace I p) // Consistent f} ≃ (atlas I M).Tensor where
  toFun f := ⟨matrices f.val, (consistent_iff _).mp f.property⟩
  invFun t := ⟨fun p => (Tensor.matrix (Smooth.Manifold.patch I p)).symm (t.val p), by
    apply (consistent_iff _).mpr
    have e (p : M) : matrices (I:=I) (fun q => (Tensor.matrix
        (Smooth.Manifold.patch I q)).symm (t.val q)) p = t.val p :=
      (Tensor.matrix (Smooth.Manifold.patch I p)).apply_symm_apply _
    intro z
    erw [e, e]
    exact t.property z⟩
  left_inv f := Subtype.ext <| funext fun p =>
    (Tensor.matrix (Smooth.Manifold.patch I p)).symm_apply_apply (f.val p)
  right_inv t := Subtype.ext <| funext fun p =>
    (Tensor.matrix (Smooth.Manifold.patch I p)).apply_symm_apply (t.val p)

def bilinear : Bilinear (glued I M) ≃ (atlas I M).Tensor :=
  (tensorDescent I M Bool).trans (matrixEquiv I M)

def ordinaryBilinear : Bilinear (glued I M) ≃ (classicalAtlas I M).Tensor :=
  (bilinear I M).trans (presentation I M).tensor.symm

variable {I M}

theorem pairing_at (g : Bilinear (glued I M)) {p : M} (x : Here I p A)
    (v w : TangentAt (chartSpace I p) x) :
    Bilinear.value g (push (into I p) v) (push (into I p) w) =
      ∑ i, ∑ j, coords x v i * coords x w j *
        character (X:=chartSpace I p) x ((bilinear I M g).val p i j) := by
  let s := localTensor g p
  have e : PathTuple.along (into I p) (.of x (Tensor.two v w)) =
      .of ((into I p).app x) (Tensor.two (push (into I p) v) (push (into I p) w)) := by
    refine PathTuple.ext ?_ ?_
    · rfl
    intro i
    cases i <;> rfl
  exact (congrArg (g.val.val A) e.symm).trans (Bilinear.components s x v w)

end Spacetime
end GR.Synthetic
