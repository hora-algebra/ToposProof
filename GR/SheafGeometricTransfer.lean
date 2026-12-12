import GR.SheafSecondDerivative
import GR.GeometricTransfer

/-!
# Naturality of the connector and curvature traces on the sheaf

The second differential transports the double-path input of the
connector. The equation is an equality of sheaf maps, so it applies
to squares spanning multiple charts in their parameters.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {A : Stage}

theorem connector_value (K : Connector X) (z : X.obj A.tangent.tangent) :
    (connectionOf K).map.app ((doubleUnit X).app (A:=A) z) = (pathUnit X).app (K.map.app z) :=
  (double_local X).extend_app (path_sheaf X) ((pathUnit X).comp K.map) z

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (J → ℝ) N]
  [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  (a : LocalMap (glued I M) (glued J N)) (g : MetricTensor (glued J N))

theorem connection_pull :
    (derivative (atlasMap a)).comp (geometryOf (pullMetric a g)).connection.map =
      (geometryOf g).connection.map.comp (derivative (derivative (atlasMap a))) := by
  apply double_ext a (path_sheaf _)
  intro U p q m A z
  let f := atlasMap a
  let L := connection (pullMetric a g)
  let K := connection g
  let d := Etale.connection p.etale L
  have b : p.map.app (d.map.app z) = L.map.app (p.map.app z) :=
    congrArg (fun t => t.app (A:=A) z) (Etale.intertwines p.etale L)
  have c : q.map.app (d.map.app z) = K.map.app (q.map.app z) := by
    have j : d = Etale.connection q.etale K := (match_data a g m).1
    rw [j]
    exact congrArg (fun t => t.app (A:=A) z) (Etale.intertwines q.etale K)
  have e := atlas_matches a p q m
  have h := congrArg (fun t => t.app (A:=A) (d.map.app z)) (derivative_on f p.map q.map e)
  have r := congrArg (fun t => t.app (A:=A) z) (double_on f p.map q.map e)
  change (derivative f).app ((connectionOf L).map.app ((doubleUnit _).app (p.map.app z))) =
    (connectionOf K).map.app ((derivative (derivative f)).app ((doubleUnit _).app (p.map.app z)))
  change (derivative (derivative f)).app ((doubleUnit _).app (p.map.app z)) =
    (doubleUnit _).app (q.map.app z) at r
  rw [r,connector_value,connector_value,← b,← c]
  exact h

theorem ricci_pull :
    (geometryOf (pullMetric a g)).ricci.val =
      (geometryOf g).ricci.val.comp (along Bool (atlasMap a)) := by
  change (tensorOf (ricciPaths (pullMetric a g))).val = _
  rw [ricci_change]
  exact source_pull a (ricciPaths g)

theorem curvature_scalar_pull :
    (geometryOf (pullMetric a g)).scalar = (geometryOf g).scalar.comp (atlasMap a) := by
  change functionOf (scalarPaths (pullMetric a g)) = _
  rw [scalar_change]
  exact scalar_pull a _

end GR.Synthetic.Formal
