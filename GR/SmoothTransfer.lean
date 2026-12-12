import GR.GeometricTransfer
import GR.OrientedTransfer

/-!
# Classical formula for the transferred fields

The coordinate expression of a pullback is recovered on every overlap
of a source and a target chart. In particular the metric and the source
are evaluated on two vectors pushed by the ordinary Fréchet derivative.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth Fan
open scoped ContDiff _root_.Manifold
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {U : Domain I} {V : Domain J}

omit [DecidableEq I] in
theorem read_real (s : Functions U) (x : Pt U body) :
    character (X:=openSpace U) x s = eval (realPoint x) ((smoothEquiv U).symm s) := by
  obtain ⟨f,rfl⟩ := (smoothEquiv U).surjective s
  rw [RingEquiv.symm_apply_apply]
  rfl

omit [DecidableEq J] in
theorem tangent_body (F : Map U V) (x : Point U) (v : I → ℝ) :
    coords ((realizeMap F).app (bodyPoint x))
      (push (realizeMap F) ((coords (bodyPoint x)).symm v)) = F.push x v := by
  funext j
  have e := congrArg (fun z : Pt V body.tangent => (z.val j).snd)
    (tangent_map F (bodyPoint x) v)
  have formula : F.push x v j = ∑ i, v i * eval x (F.jac j i) := by
    simp only [Map.jac_apply]
    exact expand ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) j).comp
      (fderiv ℝ F.fn x.val)) v
  exact e.trans formula.symm

namespace Spacetime
variable {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (J → ℝ) N]
  [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  (d : M ≃ₘ⟮𝓘(ℝ, I → ℝ), 𝓘(ℝ, J → ℝ)⟯ N) (p : M) (q : N)

omit [DecidableEq I] [DecidableEq J] in
def chartOf (x : Point (region d p q)) : Point (Smooth.Manifold.patch I p) :=
  ⟨x.val,x.property.1⟩

omit [DecidableEq J] [IsManifold 𝓘(ℝ, J → ℝ) ∞ N] in
theorem direct_value (s : Bilinear (glued I M)) (x : Pt (region d p q) body)
    (v w : TangentAt (openSpace (region d p q)) x) :
    s.value (push (direct d p q).map v) (push (direct d p q).map w) =
    pairing ((ordinaryBilinear I M s).val p) (chartOf d p q (realPoint x))
      (coords x v) (coords x w) := by
  let h : (region d p q).carrier ⊆ (Smooth.Manifold.patch I p).carrier := fun _ h => h.1
  let t := (includeOpen h).app x
  have e := pairing_at s t (push (includeOpen h) v) (push (includeOpen h) w)
  refine e.trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (coords x v i * coords x w j * ·) (read_real ((bilinear I M s).val p i j) t)

theorem across_value (s : Bilinear (glued J N)) (x : Point (region d p q)) (v w : I → ℝ) :
    let F := convertChart d p q
    s.value (push (across d p q).map ((coords (bodyPoint x)).symm v))
      (push (across d p q).map ((coords (bodyPoint x)).symm w)) =
    pairing ((ordinaryBilinear J N s).val q) (chartOf d.symm q p (F.atPt x))
      (F.push x v) (F.push x w) := by
  intro F
  have e := direct_value d.symm q p s ((realizeMap F).app (bodyPoint x))
    (push (realizeMap F) ((coords (bodyPoint x)).symm v))
    (push (realizeMap F) ((coords (bodyPoint x)).symm w))
  refine e.trans ?_
  rw [tangent_body,tangent_body,body_map]
  rfl

theorem covariant_pull (s : Bilinear (glued J N)) (x : Point (region d p q)) (v w : I → ℝ) :
    let F := convertChart d p q
    pairing ((ordinaryBilinear I M (pullSource (localDiff d) s)).val p) (chartOf d p q x) v w =
    pairing ((ordinaryBilinear J N s).val q) (chartOf d.symm q p (F.atPt x))
      (F.push x v) (F.push x w) := by
  intro F
  let u := (coords (bodyPoint x)).symm v
  let t := (coords (bodyPoint x)).symm w
  have e := congrArg (fun b : Bilinear (openSpace (region d p q)) => b.value u t)
    (match_source (localDiff d) (matches_diff d p q) s)
  exact (direct_value d p q _ _ u t).symm.trans
    ((Bilinear.value_pull _ _ _ u t).symm.trans
      (e.trans ((Bilinear.value_pull _ _ _ u t).trans (across_value d p q s x v w))))

theorem metric_pull (g : MetricTensor (glued J N)) (x : Point (region d p q)) (v w : I → ℝ) :
    let F := convertChart d p q
    pairing (U:=Smooth.Manifold.patch I p)
      ((ordinaryMetric I M (pullMetric (localDiff d) g)).g.val p) (chartOf d p q x) v w =
    pairing (U:=Smooth.Manifold.patch J q) ((ordinaryMetric J N g).g.val q)
      (chartOf d.symm q p (F.atPt x)) (F.push x v) (F.push x w) := by
  intro F
  let u := (coords (bodyPoint x)).symm v
  let t := (coords (bodyPoint x)).symm w
  have e := congrArg (fun b : MetricTensor (openSpace (region d p q)) => b.val.value u t)
    (match_metric (localDiff d) (matches_diff d p q) g)
  exact (direct_value d p q (pullMetric (localDiff d) g).val _ u t).symm.trans
    ((Bilinear.value_pull (glued_fans I M) _ _ u t).symm.trans
      (e.trans ((Bilinear.value_pull (glued_fans J N) _ _ u t).trans
        (across_value d p q g.val x v w))))

end Spacetime
end GR.Synthetic
