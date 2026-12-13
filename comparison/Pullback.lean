import comparison.Solutions
import GR.SheafNaturality

/-! Pullback on arbitrary metrics and finite path tuples. The residual law
is preserved and reflected even before restricting to Lorentz solutions. -/
namespace ToposProof.Gravity.Equation
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime
open scoped ContDiff Manifold
noncomputable section

theorem along_surjective {X Y : Space.{1}} (e : Iso X Y) (K : Type) (A : Stage) :
    Function.Surjective ((along K e.hom).app (A := A)) := by
  intro y
  refine ⟨(along K e.inv).app y, Fibre.ext ?_ (fun i => Family.ext ?_)⟩
  · exact (e.component A).apply_symm_apply y.base
  · intro B f d
    exact (e.component B).apply_symm_apply ((y.leg i).app f d)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (Four → ℝ) N]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ N]
  (e : LocalEquiv (glued Four M) (glued Four N))

def changeMetric : MetricField (glued Four N) ≃ MetricField (glued Four M) :=
  (metrics Four N).symm.trans ((metricTransfer e).trans (metrics Four M))

theorem change_of (g : MetricTensor (glued Four N)) :
    changeMetric e (metrics Four N g) = metrics Four M (pullMetric e.toMap g) := by
  simp only [changeMetric, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem metric_map (G : MetricField (glued Four N)) :
    (changeMetric e G).val.val = G.val.val.comp (along Bool (atlasIso e).hom) := by
  obtain ⟨g, rfl⟩ := (metrics Four N).surjective G
  rw [change_of]
  exact metric_pull e.toMap g

theorem connector_map (G : MetricField (glued Four N)) :
    (derivative (atlasIso e).hom).comp (canonical (changeMetric e G)).connection.map =
    (canonical G).connection.map.comp (derivative (derivative (atlasIso e).hom)) := by
  obtain ⟨g, rfl⟩ := (metrics Four N).surjective G
  rw [change_of, ← determined (geometryOf g), ← determined (geometryOf (pullMetric e.toMap g))]
  exact connection_pull e.toMap g

theorem ricci_map (G : MetricField (glued Four N)) :
    (canonical (changeMetric e G)).ricci.val =
      (canonical G).ricci.val.comp (along Bool (atlasIso e).hom) := by
  obtain ⟨g, rfl⟩ := (metrics Four N).surjective G
  rw [change_of, ← determined (geometryOf g), ← determined (geometryOf (pullMetric e.toMap g))]
  exact ricci_pull e.toMap g

theorem scalar_map (G : MetricField (glued Four N)) :
    (canonical (changeMetric e G)).scalar = (canonical G).scalar.comp (atlasIso e).hom := by
  obtain ⟨g, rfl⟩ := (metrics Four N).surjective G
  rw [change_of, ← determined (geometryOf g), ← determined (geometryOf (pullMetric e.toMap g))]
  exact curvature_scalar_pull e.toMap g

variable (Λ κ : (Ordinary N).Scalar) (S : (Ordinary N).Tensor)

/-- A value in the full test ring, retaining even nilpotent coefficients. -/
def discrepancy (G : MetricField (glued Four N)) (A : Stage)
    (p : (pairs (glued Four N)).space.obj A) : R.obj A :=
  (canonical G).ricci.val.app p +
    ((functionOf (pathScalar Λ)).app p.base -
      constants A (A.scalar (1/2)) * (canonical G).scalar.app p.base) * G.val.val.app p -
    (functionOf (pathScalar κ)).app p.base * (tensorOf (pathSource S)).val.app p

theorem test_equation (G : MetricField (glued Four N)) :
    EquationAt Λ κ S G ↔ ∀ A p, discrepancy Λ κ S G A p = 0 := by
  unfold EquationAt OnPairs
  rw [zero_iff, atEach_iff]
  simp only [discrepancy, sub_eq_zero]
  rfl

theorem discrepancy_map (G : MetricField (glued Four N)) (A : Stage)
    (p : (pairs (glued Four M)).space.obj A) :
    discrepancy (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S) (changeMetric e G) A p =
    discrepancy Λ κ S G A ((along Bool (atlasIso e).hom).app p) := by
  unfold discrepancy
  rw [metric_map, ricci_map, scalar_map, coupling_law, coupling_law, source_law]
  rfl

theorem equation_map (G : MetricField (glued Four N)) :
    EquationAt Λ κ S G ↔
      EquationAt (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S) (changeMetric e G) := by
  rw [test_equation, test_equation]
  constructor
  · intro h A p
    exact (discrepancy_map e Λ κ S G A p).trans (h A _)
  · intro h A p
    obtain ⟨q, rfl⟩ := along_surjective (atlasIso e) Bool A p
    exact (discrepancy_map e Λ κ S G A q).symm.trans (h A q)

#print axioms along_surjective
#print axioms connector_map
#print axioms ricci_map
#print axioms scalar_map
#print axioms test_equation
#print axioms discrepancy_map
#print axioms equation_map
end
end ToposProof.Gravity.Equation
