import GR.FrameLocality

/-!
# Change of atlas for the sourced Einstein equation

A single lift around each real point suffices because of smooth locality.
On that open all generalized stages, horizontal lifts and both curvature
traces are carried by the same maps. Sources and couplings are transported
together with the metric.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth FieldKind
open scoped ContDiff _root_.Manifold

variable {I J : Type} [Fintype I] [Fintype J]
  {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (J → ℝ) N]
  [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  (a : LocalMap (glued I M) (glued J N))

theorem local_lift (y : (glued I M).obj body) :
    ∃ (U : Domain I) (p : Probe U (glued I M)) (q : Probe U (glued J N)) (x : Pt U body),
      p.map.app x = y ∧ Matches a.act p q := by
  obtain ⟨s,z,rfl⟩ := representatives y
  obtain ⟨V,h,hz,q,k⟩ := a.localize (preferred I s) (realPoint z)
  exact ⟨V,(preferred I s).pre (.inc h),q,bodyPoint ⟨z.val,hz⟩,rfl,k⟩

def pullMetric : MetricTensor (glued J N) → MetricTensor (glued I M) :=
  change (metrics_ready I M) (metrics_ready J N) a

def pullScalar : Scalar (glued J N) → Scalar (glued I M) :=
  change (scalars_ready I M) (scalars_ready J N) a

def pullSource : Bilinear (glued J N) → Bilinear (glued I M) :=
  change (tensors_ready I M Bool) (tensors_ready J N Bool) a

def pullVector : VectorField (glued J N) → VectorField (glued I M) :=
  change (vectors_ready I M) (vectors_ready J N) a

section Lifts
variable {K : Type} [Fintype K] {U : Domain K}
  {p : Probe U (glued I M)} {q : Probe U (glued J N)}

theorem match_metric (h : Matches a.act p q) (g : MetricTensor (glued J N)) :
    Etale.metric p.etale (Tensor.chart_fans _) (glued_fans I M) (pullMetric a g) =
    Etale.metric q.etale (Tensor.chart_fans _) (glued_fans J N) g :=
  change_spec (metrics_ready I M) (metrics_ready J N) a g p q h

theorem match_scalar (h : Matches a.act p q) (s : Scalar (glued J N)) :
    Synthetic.restrict p.map (pullScalar a s) = Synthetic.restrict q.map s :=
  change_spec (scalars_ready I M) (scalars_ready J N) a s p q h

theorem match_source (h : Matches a.act p q) (s : Bilinear (glued J N)) :
    Tensor.pull (glued_fans I M) p.map (pullSource a s) =
    Tensor.pull (glued_fans J N) q.map s :=
  change_spec (tensors_ready I M Bool) (tensors_ready J N Bool) a s p q h

theorem match_vector (h : Matches a.act p q) (v : VectorField (glued J N)) :
    Etale.field p.etale (pullVector a v) = Etale.field q.etale v :=
  change_spec (vectors_ready I M) (vectors_ready J N) a v p q h

end Lifts

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
theorem einstein_change {g : MetricTensor (glued J N)}
    {Λ κ : Scalar (glued J N)} {S : Bilinear (glued J N)} (h : Einstein g Λ κ S) :
    Einstein (pullMetric a g) (pullScalar a Λ) (pullScalar a κ) (pullSource a S) := by
  apply (intrinsic_iff _ _ _ _).mpr
  apply (body_balance _ _ _ _ _).mpr
  intro y
  obtain ⟨U,p,q,x,rfl,k⟩ := local_lift a y
  apply einstein_at_image _ _ _ _ (Tensor.chart_fans U) p.etale
    (k:=Etale.metric p.etale (Tensor.chart_fans _) (glued_fans I M) (pullMetric a g))
    (pull_isometry (glued_fans I M) p.map _) _ x
  rw [match_metric a k,match_scalar a k,match_scalar a k,match_source a k]
  exact h.pull (Tensor.chart_fans U) (glued_fans J N) q.etale

variable (e : LocalEquiv (glued I M) (glued J N))

omit [DecidableEq I] [DecidableEq J] in
def metricTransfer : MetricTensor (glued J N) ≃ MetricTensor (glued I M) :=
  FieldKind.equivalence (metrics_ready I M) (metrics_ready J N) e

omit [DecidableEq I] [DecidableEq J] in
def vectorTransfer : VectorField (glued J N) ≃ VectorField (glued I M) :=
  FieldKind.equivalence (vectors_ready I M) (vectors_ready J N) e

omit [DecidableEq I] [DecidableEq J] in
def sourceTransfer : Bilinear (glued J N) ≃ Bilinear (glued I M) :=
  FieldKind.equivalence (tensors_ready I M Bool) (tensors_ready J N Bool) e

omit [DecidableEq I] [DecidableEq J] in
def scalarTransfer : Scalar (glued J N) ≃ Scalar (glued I M) :=
  FieldKind.equivalence (scalars_ready I M) (scalars_ready J N) e

theorem einstein_transfer (g : MetricTensor (glued J N))
    (Λ κ : Scalar (glued J N)) (S : Bilinear (glued J N)) :
    Einstein g Λ κ S ↔ Einstein (metricTransfer e g) (scalarTransfer e Λ)
      (scalarTransfer e κ) (sourceTransfer e S) := by
  refine ⟨einstein_change e.toMap,fun h => ?_⟩
  have b : Einstein ((metricTransfer e).symm (metricTransfer e g))
      ((scalarTransfer e).symm (scalarTransfer e Λ)) ((scalarTransfer e).symm (scalarTransfer e κ))
      ((sourceTransfer e).symm (sourceTransfer e S)) := einstein_change e.invMap h
  simpa only [Equiv.symm_apply_apply] using b

end GR.Synthetic.Spacetime
