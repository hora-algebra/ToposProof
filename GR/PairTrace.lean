import GR.ChartConnector
import GR.FibreTrace
import GR.PathEquation

/-!
# Metric trace of a pairing on one tangent fibre

The second pairing may depend on additional parameters at the point.
A matrix description in one frame proves the trace formula for every frame.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.PerfectPairing
open scoped ContDiff Manifold
universe u
variable {X : Space.{u}} {I : Type} [Fintype I] [DecidableEq I]
  {A : Stage} {x : X.obj A}

theorem Frame.contractAt (F : Frame (X:=X) x I) (glue : Fans X)
    (g : Bilinear X) (r : TangentAt X x → TangentAt X x → A.ring) (G H R : I → I → A.ring) (m : Metric G H)
    (hg : ∀ v w, g.value v w = gram G (F.basis v) (F.basis w))
    (hr : ∀ v w, r v w = gram R (F.basis v) (F.basis w)) :
    ∃ L : TangentAt X x → TangentAt X x, (∀ v w, g.value v (L w) = r v w) ∧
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

end GR.Synthetic
