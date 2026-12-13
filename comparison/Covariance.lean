import comparison.Applied
import comparison.Naturality

/-! The atlas presentation is stable under actual changes of metric and
observer. The data Λ, κ and S are transported along the same map. -/
namespace ToposProof.Gravity.Jet
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime Four
open scoped ContDiff Manifold
noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (K → ℝ) M]
  [IsManifold 𝓘(ℝ, K → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (K → ℝ) N]
  [IsManifold 𝓘(ℝ, K → ℝ) ∞ N]
  (e : LocalEquiv (glued K M) (glued K N))
  (Λ κ : (Ordinary N).Scalar) (S : (Ordinary N).Tensor) (c : Certified)

include c in
theorem preserved (G : MetricField (glued K N)) :
    Presented Λ κ S G ↔
      Presented (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S) (Equation.changeMetric e G) :=
  (plots Λ κ S c G).trans ((Equation.equation_map e Λ κ S G).trans (plots _ _ _ c _).symm)

def pull : Solutions Λ κ S ≃
    Solutions (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S) :=
  ((Equation.changeMetric e).prodCongr (Equation.changeSection e)).subtypeEquiv fun z =>
    and_congr (Equation.lorentz_map e z.1)
      (and_congr (Equation.cooriented_map e z.1 z.2 z.2) (preserved e Λ κ S c z.1))

theorem pull_global (z : Solutions Λ κ S) :
    toGlobal _ _ _ c (pull e Λ κ S c z) =
      Equation.pull e Λ κ S (toGlobal Λ κ S c z) := by
  apply Subtype.ext
  rfl

theorem natural (z : SmoothSpacetimes Λ κ S) :
    correspondence _ _ _ c (ordinaryTransfer e Λ κ S z) =
      pull e Λ κ S c (correspondence Λ κ S c z) := by
  apply (toGlobal _ _ _ c).injective
  rw [pull_global]
  simp only [correspondence, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact Equation.natural e Λ κ S z

variable (d : M ≃ₘ⟮𝓘(ℝ, K → ℝ), 𝓘(ℝ, K → ℝ)⟯ N)

theorem diffeomorphism (z : SmoothSpacetimes Λ κ S) :
    correspondence _ _ _ c (ordinaryTransfer (rechart d) Λ κ S z) =
      pull (rechart d) Λ κ S c (correspondence Λ κ S c z) :=
  natural (rechart d) Λ κ S c z

#print axioms preserved
#print axioms natural
#print axioms diffeomorphism
end
end ToposProof.Gravity.Jet
