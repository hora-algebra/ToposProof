import GR.DivergenceIsometry

/-!
# A current as the metric dual of the measured divergence

More generally the right hand side can be any pairing with a vector
field. This covers the force exerted by a two-form on that current.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open Fan GR.Smooth PerfectPairing
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {q : M} {A : Stage}
  (g : MetricTensor (glued I M)) (t s : Bilinear (glued I M)) (J : VectorField (glued I M))

def CurrentBalance : Prop :=
  ∀ (A : Stage) (x : (glued I M).obj A) (v : TangentAt (glued I M) x),
    (connection g).DivergesAt (horizontal_exists g) g.val t v (s.value v (J.value x))

theorem pair_with_section (z : Here I q A) (w : TangentAt (glued I M) ((into I q).app z)) :
    s.value w (J.value ((into I q).app z)) =
      form (fun j => Grid.read z (lower ((bilinear I M s).val q) ((vectorFields I M J).val q) j))
        ((localFrame z).basis w) := by
  rw [local_gram,contraction]
  refine congrArg (fun a => form a ((localFrame z).basis w)) ?_
  funext j
  let f : ((atlas I M).patch q).ring →+* A.ring := Grid.read z
  change _ = f _
  unfold lower
  erw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [field_coords]
  exact (map_mul f ((bilinear I M s).val q j i) ((vectorFields I M J).val q i)).symm

theorem current_iff : CurrentBalance g t s J ↔
    ∀ q i, chartDiv g t q i = lower ((bilinear I M s).val q) ((vectorFields I M J).val q) i := by
  constructor
  · intro h q i
    let U := Smooth.Manifold.patch I q
    let z : Here I q (chartStage U) := genericPoint U
    let w := (localFrame z).basis.symm (axis i)
    have e := (connection g).divergence_unique (horizontal_exists g) g (frames I M)
      (divergence_read g t z w) (h _ _ w)
    rw [pair_with_section,show (localFrame z).basis w = axis i from Equiv.apply_symm_apply _ _,
      coordinate,coordinate] at e
    exact (smoothEquiv U).symm.injective e
  · intro h B y w
    obtain ⟨q,z,rfl⟩ := representatives y
    rw [pair_with_section]
    have e := divergence_read g t z w
    simp only [h] at e
    exact e

end GR.Synthetic.Spacetime
