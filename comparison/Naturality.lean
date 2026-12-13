import comparison.Pullback

/-! Compare the actual pullbacks of the metric and the observer. The
restriction to the interpreted equation uses the discrepancy transformation
on path pairs. The same comparison descends to time orientations. -/
namespace ToposProof.Gravity.Equation
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime
open scoped ContDiff Manifold
noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (Four → ℝ) N]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ N]
  (e : LocalEquiv (glued Four M) (glued Four N))

def changeSection : Formal.Section (glued Four N) ≃ Formal.Section (glued Four M) :=
  (fields Four N).symm.trans ((vectorTransfer e).trans (fields Four M))

theorem observer_map (v : Formal.Section (glued Four N)) :
    (derivative (atlasIso e).hom).comp (changeSection e v).val =
      v.val.comp (atlasIso e).hom := by
  obtain ⟨u, rfl⟩ := (fields Four N).surjective v
  simp only [changeSection, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact vector_pull e.toMap u

theorem lorentz_map (G : MetricField (glued Four N)) :
    Formal.Lorentz G.val ↔ Formal.Lorentz (changeMetric e G).val := by
  obtain ⟨g, rfl⟩ := (metrics Four N).surjective G
  simp only [changeMetric, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (Formal.lorentz_iff g.val).trans ((lorentz_transfer e g).trans
    (Formal.lorentz_iff (metricTransfer e g).val).symm)

theorem cooriented_map (G : MetricField (glued Four N)) (v w : Formal.Section (glued Four N)) :
    Formal.Cooriented G.val v w ↔
      Formal.Cooriented (changeMetric e G).val (changeSection e v) (changeSection e w) := by
  obtain ⟨g, rfl⟩ := (metrics Four N).surjective G
  obtain ⟨a, rfl⟩ := (fields Four N).surjective v
  obtain ⟨b, rfl⟩ := (fields Four N).surjective w
  simp only [changeMetric, changeSection, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (Formal.cooriented_iff g.val a b).trans ((cooriented_transfer e g a b).trans
    (Formal.cooriented_iff (metricTransfer e g).val (vectorTransfer e a) (vectorTransfer e b)).symm)

variable (Λ κ : (Ordinary N).Scalar) (S : (Ordinary N).Tensor)

def pull : Models Λ κ S ≃
    Models (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S) :=
  ((changeMetric e).prodCongr (changeSection e)).subtypeEquiv fun z =>
    and_congr (lorentz_map e z.1)
      (and_congr (cooriented_map e z.1 z.2 z.2) (equation_map e Λ κ S z.1))

theorem pull_agrees (z : Models Λ κ S) :
    toPlots _ _ _ (pull e Λ κ S z) = Formal.transfer e Λ κ S (toPlots Λ κ S z) := by
  apply Subtype.ext
  rfl

theorem natural (z : SmoothSpacetimes Λ κ S) :
    compare _ _ _ (ordinaryTransfer e Λ κ S z) = pull e Λ κ S (compare Λ κ S z) := by
  apply (toPlots _ _ _).injective
  rw [agrees, pull_agrees, agrees, Formal.naturality]

def pullOriented : Quotient (orientation Λ κ S) ≃
    Quotient (orientation (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S)) := by
  refine Quotient.congr (pull e Λ κ S) ?_
  intro z w
  rw [orientation_iff, orientation_iff]
  exact and_congr (changeMetric e).apply_eq_iff_eq.symm
    (cooriented_map e z.val.1 z.val.2 w.val.2)

theorem oriented_natural (z : Quotient (smoothOrientation Λ κ S)) :
    oriented _ _ _ (ordinaryOrientedTransfer e Λ κ S z) =
      pullOriented e Λ κ S (oriented Λ κ S z) := by
  induction z using Quotient.inductionOn with
  | _ z => exact congrArg (Quotient.mk _) (natural e Λ κ S z)

variable (d : M ≃ₘ⟮𝓘(ℝ, Four → ℝ), 𝓘(ℝ, Four → ℝ)⟯ N)

theorem diffeomorphism_natural (z : SmoothSpacetimes Λ κ S) :
    compare _ _ _ (ordinaryTransfer (rechart d) Λ κ S z) =
      pull (rechart d) Λ κ S (compare Λ κ S z) :=
  natural (rechart d) Λ κ S z

#print axioms observer_map
#print axioms pull_agrees
#print axioms natural
#print axioms oriented_natural
#print axioms diffeomorphism_natural
end
end ToposProof.Gravity.Equation
