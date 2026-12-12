import GR.FormalProbe

/-!
# Scalar, tensor and observer pullback along sheaf changes of atlas

These equalities of morphisms compute the action on arbitrary plots.
Tensor slots are acted on by the internal differential. Vector fields
are related through the same differential.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
variable {I J K : Type} [Fintype I] [Fintype J]
  {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (J → ℝ) N]
  [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  (a : LocalMap (glued I M) (glued J N))

theorem scalar_pull (s : Scalar (glued J N)) :
    functionOf (pullScalar a s) = (functionOf s).comp (atlasMap a) := by
  apply atlas_ext a line_sheaf
  intro L _ U p q m
  change (functionOf _).comp _ = (functionOf _).comp ((atlasMap a).comp (onProbe p))
  rw [atlas_matches a p q m]
  apply Morph.ext
  intro A x
  have e := congrArg (fun r : Scalar (openSpace U) => r.val A x) (match_scalar a m s)
  exact (function_value _ (p.map.app x)).trans ((congrArg (constants A) e).trans
    (function_value _ (q.map.app x)).symm)

theorem tensor_pull [Fintype K] [DecidableEq K] (r : Tensor (glued I M) K)
    (s : Tensor (glued J N) K)
    (h : ∀ {U : Domain I} (p : Probe U (glued I M)) (q : Probe U (glued J N)),
      Matches a.act p q → Tensor.pull (glued_fans I M) p.map r =
        Tensor.pull (glued_fans J N) q.map s) :
    (tensorOf r).val = (tensorOf s).val.comp (along K (atlasMap a)) := by
  apply along_ext a line_sheaf
  intro U p q m A z
  have e := congrArg (fun t : Tensor (openSpace U) K => t.val.val A z) (h p q m)
  have d := along_on (atlasMap a) p.map q.map (atlas_matches a p q m) z
  exact (pathFunction_value r.val _).trans ((congrArg (constants A) e).trans
    ((pathFunction_value s.val (z.along q.map)).symm.trans
      (congrArg (tensorOf s).val.app d.symm)))

theorem source_pull (s : Bilinear (glued J N)) :
    (tensorOf (pullSource a s)).val = (tensorOf s).val.comp (along Bool (atlasMap a)) :=
  tensor_pull a _ _ fun _ _ m => match_source a m s

theorem metric_pull (g : MetricTensor (glued J N)) :
    (tensorOf (pullMetric a g).val).val = (tensorOf g.val).val.comp (along Bool (atlasMap a)) :=
  tensor_pull a _ _ fun _ _ m => congrArg Subtype.val (match_metric a m g)

theorem vector_pull (v : VectorField (glued J N)) :
    (derivative (atlasMap a)).comp (sectionOf (pullVector a v)).val =
      (sectionOf v).val.comp (atlasMap a) := by
  apply atlas_ext a (path_sheaf _)
  intro L _ U p q m
  change _ = (sectionOf v).val.comp ((atlasMap a).comp (onProbe p))
  rw [atlas_matches a p q m]
  let w := Etale.field p.etale (pullVector a v)
  have ep : w.Related (pullVector a v) p.map := Etale.field_related _ _
  have eq : w.Related v q.map := by
    unfold w
    rw [match_vector a m]
    exact Etale.field_related _ _
  apply Morph.ext
  intro A x
  have d := congrArg (fun f => f.app (w.sectionMap.app x))
    (derivative_on (atlasMap a) p.map q.map (atlas_matches a p q m))
  change (derivative (atlasMap a)).app
      ((pathUnit _).app ((T.map p.map).app (w.sectionMap.app x))) =
      (pathUnit _).app ((T.map q.map).app (w.sectionMap.app x)) at d
  rw [ep x,eq x] at d
  exact (congrArg (derivative (atlasMap a)).app (section_value _ _)).trans
    (d.trans (section_value v _).symm)

end GR.Synthetic.Formal
