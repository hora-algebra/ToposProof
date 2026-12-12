import GR.MaxwellAtlas
import GR.MaxwellClosed
import GR.DivergenceIsometry
import GR.SpacetimeAction

/-!
# Maxwell fields on synthetic spacetime

The homogeneous equation uses the exterior derivative. The source-free
inhomogeneous equation uses the measured divergence on parallel paths.
The resulting stress pairing is symmetric, trace-free in dimension four
and conserved at every generalized point.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth PerfectPairing
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (g : MetricTensor (glued I M)) (F : Form (glued I M) 2)

def SourceFree : Prop :=
  Form.globalD F = Form.zero _ 3 ∧ Conserved g (Form.pairing F)

def electromagnetic : Bilinear (glued I M) :=
  (bilinear I M).symm ((fromPaths g).electromagnetic (bilinear I M (Form.pairing F)))

theorem electromagnetic_components (q : M) :
    (bilinear I M (electromagnetic g F)).val q =
      maxwellStress ((fromPaths g).g.val q) ((fromPaths g).h q)
        ((bilinear I M (Form.pairing F)).val q) ((fromPaths g).half q) := by
  rw [electromagnetic,Equiv.apply_symm_apply]
  rfl

theorem maxwell_alt (q : M) (i j : I) :
    (bilinear I M (Form.pairing F)).val q i j = -(bilinear I M (Form.pairing F)).val q j i :=
  Form.entries_skew (Form.chart F q) i j

theorem homogeneous (closed : Form.globalD F = Form.zero _ 3) (q : M) :
    let C := cov2 (atlas I M |>.patch q).d ((fromPaths g).gamma q)
      ((bilinear I M (Form.pairing F)).val q)
    ∀ i j k, C i j k + C j k i + C k i j = 0 := by
  let N := fromPaths g
  exact (Form.covariant_closed (Form.chart F q) (Γ:=N.gamma q)
    (christoffel_torsionFree (N.metric q) _ _)).mp ((Form.closed_iff_charts F).mp closed q)

theorem electromagnetic_conservation (free : SourceFree g F) :
    Conserved g (electromagnetic g F) := by
  obtain ⟨closed,j⟩ := free
  rw [conserved_iff] at j ⊢
  intro q i
  rw [chartDiv,electromagnetic_components]
  let N := fromPaths g
  exact maxwell_conservation (N.metric q) (atlas I M |>.patch q).partials
    (christoffel_compatible (N.metric q) _ (N.two q)) (N.two q) (maxwell_alt F q)
    (homogeneous g F closed q) (j q) i

theorem electromagnetic_trace (dim : Fintype.card I = 4) :
    Contraction g.val (electromagnetic g F) 0 := by
  intro A y
  obtain ⟨q,z,rfl⟩ := representatives y
  have e : trace (inverseAt g z) (atMatrix (electromagnetic g F) z) = 0 := by
    let f : ((atlas I M).patch q).ring →+* A.ring := Grid.read z
    have tr (a b : I → I → ((atlas I M).patch q).ring) :
        trace (fun i j => f (a i j)) (fun i j => f (b i j)) = f (trace a b) := by
      simp only [trace,map_sum,map_mul]
    refine (tr ((fromPaths g).h q) ((bilinear I M (electromagnetic g F)).val q)).trans ?_
    rw [electromagnetic_components,maxwellStress_trace_zero ((fromPaths g).metric q)
      ((fromPaths g).two q) dim,map_zero]
  have s := (localFrame z).contract (glued_fans I M) _ _ _ _ _ (inverse_law g z)
    (local_gram g.val z) (local_gram (electromagnetic g F) z)
  rw [e] at s
  exact s

section FourDimensions
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (Four → ℝ) N]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ N] (G : MetricTensor (glued Four N)) (E : Form (glued Four N) 2)

theorem electromagnetic_symmetric : SymmetricPairing (electromagnetic G E) := by
  rw [symmetric_components]
  intro q i j
  rw [electromagnetic_components]
  exact maxwellStress_symm ((fromPaths G).metric q) _ _ i j

end FourDimensions
end GR.Synthetic.Spacetime
