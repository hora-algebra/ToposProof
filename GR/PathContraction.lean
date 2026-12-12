import GR.ChartConnector
import GR.FibreTrace
import GR.PathEquation

/-!
# Metric trace of a natural bilinear function of paths

Raise one argument using the perfect pairing, then trace the endomorphism
of the tangent fibre. The resulting scalar agrees with the ordinary inverse
metric contraction at all generalized points.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.PerfectPairing
open scoped ContDiff Manifold
universe u
variable {X : Space.{u}} {I : Type} [Fintype I] [DecidableEq I]
  {A : Stage} {x : X.obj A}

theorem Frame.contract (F : Frame (X:=X) x I) (glue : Fans X)
    (g r : Bilinear X) (G H R : I → I → A.ring) (m : Metric G H)
    (hg : ∀ v w, g.value v w = gram G (F.basis v) (F.basis w))
    (hr : ∀ v w, r.value v w = gram R (F.basis v) (F.basis w)) :
    ∃ L : TangentAt X x → TangentAt X x, (∀ v w, g.value v (L w) = r.value v w) ∧
      HasTrace L (trace H R) := by
  let L := fun w => F.basis.symm (lower H (lower R (F.basis w)))
  let P := fun i j => ∑ k, H i k * R k j
  have e : trace H R = ∑ i, P i i := by
    unfold trace P
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [m.invSymm]
  refine ⟨L,?_,?_⟩
  · intro v w
    have h : lower G (lower H (lower R (F.basis w))) = lower R (F.basis w) :=
      funext (lower_raise m _)
    rw [hg,hr,contraction,contraction]
    unfold L
    rw [Equiv.apply_symm_apply,h]
  · rw [e]
    apply F.trace_matrix glue L P
    intro v i
    unfold L
    rw [Equiv.apply_symm_apply]
    simp only [lower, P, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace Spacetime
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (g : MetricTensor (glued I M))

def inverseAt {p : M} (z : Here I p A) (i j : I) :=
  Grid.read z ((fromPaths g).h p i j)

theorem inverse_law {p : M} (z : Here I p A) :
    Metric (atMatrix g.val z) (inverseAt g z) :=
  PerfectPairing.map ((fromPaths g).metric p) (Grid.read z)

omit [DecidableEq I] in
private theorem map_trace {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m n : I → I → R) :
    f (trace m n) = trace (fun i j => f (m i j)) (fun i j => f (n i j)) := by
  simp only [trace, map_sum, map_mul]

theorem scalar_formula {p : M} (z : Here I p A) :
    (scalarPaths g).val A ((into I p).app z) = trace (inverseAt g z) (atMatrix (ricciPaths g) z) := by
  change Grid.read z ((globalScalars I M (scalarPaths g)).val p) = _
  rw [scalarPaths, Equiv.apply_symm_apply]
  unfold atMatrix ricciPaths
  rw [Equiv.apply_symm_apply]
  exact map_trace (Grid.read z) ((fromPaths g).h p) ((fromPaths g).ricciTensor.val p)

theorem scalar_contraction : Contraction g.val (ricciPaths g) (scalarPaths g) := by
  intro A y
  obtain ⟨p,z,rfl⟩ := representatives y
  rw [scalar_formula]
  exact (localFrame z).contract (glued_fans I M) _ _ _ _ _
    (inverse_law g z) (local_gram g.val z) (local_gram (ricciPaths g) z)

end Spacetime
end GR.Synthetic
