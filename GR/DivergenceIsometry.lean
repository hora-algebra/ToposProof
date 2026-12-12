import GR.IntrinsicBalance
import GR.IsometricTrace

/-!
# Naturality of the measured divergence

An étale isometry preserves and reflects divergence values on
corresponding tangent paths. Preservation of source conservation
therefore requires no surjectivity on spacetime points.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open Fan
open scoped ContDiff Manifold
universe u v
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace (J → ℝ) N]
  [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  {g : MetricTensor (glued I M)} {k : MetricTensor (glued J N)}
  {t : Bilinear (glued I M)} {s : Bilinear (glued J N)}
  {f : Morph (glued I M) (glued J N)} (e : Etale f) (iso : Isometry f g.val k.val)
  (matchT : Isometry f t s) {A : Stage} {x : (glued I M).obj A}
include e iso matchT

theorem slope_isometry (a b w : TangentAt (glued I M) x) :
    (connection k).slope (horizontal_exists k) s (push f a) (push f b) (push f w) =
      (connection g).slope (horizontal_exists g) t a b w := by
  have eq : Tensor.pull (glued_fans J N) f s = t := by
    apply Bilinear.ext
    intro B y v u
    rw [Bilinear.value_pull]
    exact matchT v u
  rw [(connection g).slope_pull (horizontal_exists g) (connection k) (horizontal_exists k)
    f e (glued_fans J N) (isometry_connection g k f e iso),eq]

theorem divergence_isometry (w : TangentAt (glued I M) x) {r l : A.ring}
    (a : (connection g).DivergesAt (horizontal_exists g) g.val t w r)
    (b : (connection k).DivergesAt (horizontal_exists k) k.val s (push f w) l) : r = l := by
  obtain ⟨L,hL,dL⟩ := a
  obtain ⟨R,hR,dR⟩ := b
  refine HasTrace.unique (frames J N) (dL.through (glued_fans J N) e ?_) dR
  intro v
  apply separates k (frames J N)
  intro z
  obtain ⟨u,rfl⟩ := (e x).surjective z
  have sym := (k.property A (f.app x)).1
  rw [sym,iso,hL,sym,hR,slope_isometry e iso matchT]

theorem conservation_pull (h : Conserved k s) : Conserved g t := by
  obtain ⟨K,lc,hh,c⟩ := h
  have eq := K.unique _ (connection k) lc (compatible k) k.property
    (separates k (frames J N)) (squares J N)
  subst K
  refine ⟨connection g,compatible g,horizontal_exists g,?_⟩
  intro B y w
  obtain ⟨p,z,rfl⟩ := representatives y
  have u := divergence_read g t z w
  have r := divergence_isometry e iso matchT w u (c B _ _)
  rw [r] at u
  exact u

end GR.Synthetic.Spacetime
