import GR.ChangeAtlas

/-!
# Metric transport intertwines the connection and all curvature data

The two charts may have different targets. We compare their pullbacks
on each common domain and use uniqueness there. All equalities below
hold before reduction, on arbitrary generalized points of that domain.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.Smooth
open scoped ContDiff _root_.Manifold

private theorem same_aux {X : Space.{0}} (fr : Framed X) (s : HasSquares X)
    {g k : MetricTensor X} (eq : g = k) (a : IntrinsicData g) (b : IntrinsicData k) :
    a.connection = b.connection ∧ a.ricci = b.ricci ∧ a.scalar = b.scalar := by
  subst k
  rw [IntrinsicData.unique fr s a b]
  exact ⟨rfl,rfl,rfl⟩

namespace Spacetime
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
  {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (J → ℝ) N] [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  {U : Domain K} {A : Stage} {x : Pt U A}
  (a : LocalMap (glued I M) (glued J N))
  (g : MetricTensor (glued J N))
  {p : Probe U (glued I M)} {q : Probe U (glued J N)}

def probeData (p : Probe U (glued I M)) (k : MetricTensor (glued I M)) :
    IntrinsicData (Etale.metric p.etale (Tensor.chart_fans U) (glued_fans I M) k) :=
  Etale.data p.etale (Tensor.chart_fans U) (glued_fans I M)
    (pull_isometry (glued_fans I M) p.map k.val) (intrinsicData k)

theorem match_data (h : Matches a.act p q) :
    Etale.connection p.etale (connection (pullMetric a g)) =
      Etale.connection q.etale (connection g) ∧
    Tensor.pull (glued_fans I M) p.map (ricciPaths (pullMetric a g)) =
      Tensor.pull (glued_fans J N) q.map (ricciPaths g) ∧
    Synthetic.restrict p.map (scalarPaths (pullMetric a g)) =
      Synthetic.restrict q.map (scalarPaths g) :=
  same_aux (Etale.frames p.etale (glued_fans I M) (frames I M))
    (Etale.squares p.etale (squares I M)) (match_metric a h g)
    (probeData p (pullMetric a g)) (probeData q g)

theorem ricci_change :
    ricciPaths (pullMetric a g) = pullSource a (ricciPaths g) :=
  (FieldKind.tensor Bool).unique_pull a (glued_fans J N) _ (glued_fans I M)
    (FieldKind.glues_tensor Bool) (tensors_ready I M Bool).descent
    (fun _ _ h => (match_data a g h).2.1)
    (fun _ _ h => match_source a h (ricciPaths g))

theorem scalar_change :
    scalarPaths (pullMetric a g) = pullScalar a (scalarPaths g) :=
  FieldKind.scalar.unique_pull a (glued_fans J N) _ (glued_fans I M)
    FieldKind.glues_scalar (scalars_ready I M).descent
    (fun _ _ h => (match_data a g h).2.2)
    (fun _ _ h => match_scalar a h (scalarPaths g))

def probeR (p : Probe U (glued I M)) (k : MetricTensor (glued I M))
    (v w t : TangentAt (openSpace U) x) : TangentAt (openSpace U) x :=
  (Etale.tangent p.etale x).symm (riemann k (push p.map v) (push p.map w) (push p.map t))

omit [DecidableEq J] in
theorem probe_observation (p : Probe U (glued I M)) (k : MetricTensor (glued I M))
    (v w t : TangentAt (openSpace U) x) :
    let d := probeData p k
    d.connection.Measures d.lifts (Tensor.pull (glued_fans I M) p.map k.val)
      v w t (probeR p k v w t) := by
  intro d s b
  have e : push p.map (probeR p k v w t) =
      riemann k (push p.map v) (push p.map w) (push p.map t) := Etale.inverse p.etale _
  rw [Bilinear.value_pull,e,measured k _ _ _ (s.through p.map)]
  exact d.connection.observation_through d.lifts _ (connection k) (horizontal_exists k)
    p.map p.etale _ (pull_isometry (glued_fans I M) p.map k.val)
    (Etale.intertwines p.etale _) s t b

theorem riemann_change (h : Matches a.act p q) (v w t : TangentAt (openSpace U) x) :
    probeR p (pullMetric a g) v w t = probeR q g v w t := by
  let d := probeData p (pullMetric a g)
  let b := probeData q g
  let m := Etale.metric p.etale (Tensor.chart_fans U) (glued_fans I M) (pullMetric a g)
  let k := Etale.metric q.etale (Tensor.chart_fans U) (glued_fans J N) g
  have eq : m = k := match_metric a h g
  have j : d.connection = b.connection := (match_data a g h).1
  have fr := @Etale.frames _ _ p.map p.etale (glued_fans I M) (frames I M)
  apply d.connection.measures_unique d.lifts m.val (separates m fr)
    (Etale.squares p.etale (squares I M)) (probe_observation p (pullMetric a g) v w t)
  have tr : b.connection.Measures b.lifts k.val v w t (probeR q g v w t) :=
    probe_observation q g v w t
  have move (C D : Connector (openSpace U)) (e : C = D) (hc : C.Complete) (hd : D.Complete)
      (u : TangentAt (openSpace U) x) (hu : D.Measures hd k.val v w t u) :
      C.Measures hc m.val v w t u := by
    subst D
    rw [eq]
    exact hu
  exact move _ _ j d.lifts b.lifts _ tr

end Spacetime
end GR.Synthetic
