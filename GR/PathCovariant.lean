import GR.HorizontalSlope
import GR.IntrinsicEinstein

/-!
# A covariant derivative from the change in a pairing

Extend both arguments in parallel along a displacement and read the
coefficient of ε in their pairing at the endpoint. The coordinate
calculation holds for arbitrary generalized points and all three paths.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.Smooth GR.PerfectPairing
open scoped ContDiff _root_.Manifold
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage}

def Connector.slope (K : Connector X) (h : K.Complete) (T : Bilinear X)
    {x : X.obj A} (a b c : TangentAt X x) : A.ring :=
  (T.value (K.parallel h a b) (K.parallel h a c)).snd

theorem Connector.slope_pull (K : Connector X) (h : K.Complete)
    (L : Connector Y) (k : L.Complete) (f : Morph X Y) (e : Etale f) (fan : Fans Y)
    (eq : (T.map f).comp K.map = L.map.comp (T.map (T.map f)))
    (t : Bilinear Y) {x : X.obj A} (a b c : TangentAt X x) :
    L.slope k t (push f a) (push f b) (push f c) =
    K.slope h (Tensor.pull fan f t) a b c := by
  have ht (w : TangentAt X x) :
      push f (K.parallel h a w) = L.parallel k (push f a) (push f w) :=
    Subtype.ext (congrArg Square.point (K.lift_through h L k f e eq a w))
  unfold slope
  rw [Bilinear.value_pull]
  erw [ht,ht]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Grid
variable {U : Domain I} {x : Pt U A} (Γ : I → I → I → Functions U)

omit [DecidableEq I] in
theorem parallel_velocity (a b : TangentAt (openSpace U) x) (i : I) :
    (coords a.val ((connect Γ).parallel (complete Γ) a b) i).snd =
      -mv (coefficients x Γ (coords x a))
        (fun j => (coords a.val ((connect Γ).parallel (complete Γ) a b) j).fst) i := by
  let s := (connect Γ).lift (complete Γ) a b
  have h := connector_value Γ s i
  have he : (connect Γ).eval s = zeroPath (X:=openSpace U) x := (connect Γ).lift_horizontal (complete Γ) a b
  rw [he] at h
  unfold Connector.parallel
  simp only [vel_fst,vel_snd]
  exact eq_neg_of_add_eq_zero_left h.symm

theorem slope_matrix (T : Bilinear (openSpace U)) (a b c : TangentAt (openSpace U) x) :
    (connect Γ).slope (complete Γ) T a b c =
      gram (fun k i => ∑ j, read x (cov2 Synthetic.diff Γ (Tensor.matrix U T) k i j) * coords x c j)
        (coords x a) (coords x b) := by
  let G := Tensor.matrix U T
  let t := fun i j => (G i j).val A.tangent a.val
  let B := coefficients x Γ (coords x a)
  let F := fun i j => read x (G i j)
  have e := gram_horizontal B F t (fun i j => path_const a (G i j))
    _ _ (parallel_velocity Γ a b) (parallel_velocity Γ a c)
  have r (i j : I) :
      (t i j).snd - (∑ k, (B k i * F k j + B k j * F i k)) =
      ∑ k, coords x a k * read x (cov2 Synthetic.diff Γ G k i j) := by
    exact (congrArg (· - _) (path_slope a (G i j))).trans
      (direction_cov2 _ Γ G (read x) (coords x a) i j)
  simp only [r,Connector.parallel,vel_fst] at e
  unfold Connector.slope
  erw [Bilinear.components]
  exact e.trans (gram_rotate (fun k i j => read x (cov2 Synthetic.diff Γ G k i j)) _ _ _)

end Grid

namespace Spacetime
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {p : M}
  (g : MetricTensor (glued I M)) (T : Bilinear (glued I M))

def derivativeAt (z : Here I p A) (k i j : I) :=
  Grid.read z (cov2 Synthetic.diff ((fromPaths g).gamma p) ((bilinear I M T).val p) k i j)

theorem slope_components (z : Here I p A)
    (a b c : TangentAt (glued I M) ((into I p).app z)) :
    let F := localFrame z
    (connection g).slope (horizontal_exists g) T a b c =
      gram (fun k i => ∑ j, derivativeAt g T z k i j * F.basis c j) (F.basis a) (F.basis b) := by
  intro F
  obtain ⟨u,rfl⟩ := (push_bijective z).surjective a
  obtain ⟨v,rfl⟩ := (push_bijective z).surjective b
  obtain ⟨w,rfl⟩ := (push_bijective z).surjective c
  have h (r : TangentAt (chartSpace I p) z) : F.basis (push (into I p) r) = coords z r :=
    congrArg (coords z) ((tangentChart z).symm_apply_apply r)
  have e := (chartK g p).slope_pull (Grid.complete _) (connection g) (horizontal_exists g)
    (into I p) (fun y => push_bijective y) (glued_fans I M) (chartK_intertwines g p) T u v w
  rw [h,h,h]
  exact e.trans (Grid.slope_matrix _ _ _ _ _)

end Spacetime
end GR.Synthetic
