import GR.ParallelMetric

/-!
# Comparison with ordinary smooth paths on a manifold

A curve of real points is locally represented in the synthetic
spacetime exactly when its projection is smooth in the usual
manifold sense. Any chart containing the image can be used.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth GR.Smooth.Manifold Spacetime Set
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {x : ℝ → (glued I M).obj body} {J : Set ℝ} {o : IsOpen J}
  {c : LineOf o (glued I M)}

theorem Presents.smooth (h : Presents c x) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, I → ℝ) ∞ (forget ∘ x) J := by
  obtain ⟨p,y,rfl⟩ := probe_chart c
  have b : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, I → ℝ) ∞ (track y).path J :=
    contMDiffOn_iff_contDiffOn.mpr (track y).smooth
  refine ((contMDiffOn_chart_symm (x:=p)).comp b (track y).maps).congr ?_
  intro t m
  rw [Function.comp_apply,← h t m,Function.comp_apply,track_eq y m]
  rfl

theorem path_in_chart (o : IsOpen J)
    (s : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, I → ℝ) ∞ (forget ∘ x) J)
    (p : M) (h : MapsTo (forget ∘ x) J (localChart I p).source) :
    ∃ y : LineOf o (chartSpace I p), Presents ((into I p).comp y) x := by
  let b : Curve (Smooth.Manifold.patch I p) J :=
    ⟨(localChart I p) ∘ (forget ∘ x),fun _ m => (localChart I p).map_source (h m),
      contMDiffOn_iff_contDiffOn.mp (contMDiffOn_chart.comp s h)⟩
  refine ⟨b.asLine o,fun t m => ?_⟩
  apply forget_injective
  change (localChart I p).symm ((b.asLine o).app (instant o m)).val = _
  rw [← track_eq _ m,b.asLine_track o m]
  exact (localChart I p).left_inv (h m)

theorem manifold_path (o : IsOpen J) :
    SmoothPath (glued I M) J x ↔
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, I → ℝ) ∞ (forget ∘ x) J := by
  constructor
  · intro h
    apply contMDiffOn_of_locally_contMDiffOn
    intro t m
    obtain ⟨D,l,k,y,p⟩ := h t m
    exact ⟨D,l,k,p.smooth.mono inter_subset_right⟩
  intro h t m
  let p := forget (x t)
  let S := J ∩ (forget ∘ x) ⁻¹' (localChart I p).source
  have l : IsOpen S := h.continuousOn.isOpen_inter_preimage o (localChart I p).open_source
  obtain ⟨y,k⟩ := path_in_chart l (h.mono inter_subset_left) p (fun _ b => b.2)
  exact ⟨S,l,⟨m,mem_chart_source _ _⟩,_,k⟩

variable [DecidableEq I]

theorem smooth_transport (g : MetricTensor (glued I M)) (y : ℝ → M)
    (s : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, I → ℝ) ∞ y J) (o : IsOpen J) (con : IsPreconnected J) :
    FullTransport (connection g) J ((points I M).symm ∘ y) := by
  apply manifold_transport g _ o con
  exact (manifold_path o).mpr (s.congr fun t _ => (points I M).apply_symm_apply (y t))

end GR.Synthetic.Motion
