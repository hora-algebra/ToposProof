import GR.MaxwellPaths
import GR.PathCurrent

/-!
# Maxwell stress with current

Our sign convention is ∇ⁱFᵢⱼ = gⱼₖ Jᵏ. With this choice the
divergence of the field stress on a test path v is F(v,J).
-/
noncomputable section
namespace GR
open PerfectPairing

theorem current_force {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    {g h : I → I → R} (m : Metric g h) (J : I → R) (F : I → I → R) (j : I) :
    cotangentPair h (lower g J) (F j) = lower F J j := by
  unfold cotangentPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : (∑ a, h a b * lower g J a) = J b := by
    exact (Finset.sum_congr rfl fun a _ => congrArg (· * lower g J a) (m.invSymm a b)).trans
      (raise_lower m J b)
  simp only [← mul_assoc,← Finset.sum_mul,e]
  exact mul_comm _ _

namespace Synthetic.Spacetime
open scoped ContDiff Manifold
universe u
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (g : MetricTensor (glued I M)) (F : Form (glued I M) 2)
  (J : VectorField (glued I M))

def MaxwellWithCurrent : Prop :=
  Form.globalD F = Form.zero _ 3 ∧ CurrentBalance g (Form.pairing F) g.val J

theorem lorentz_force (law : MaxwellWithCurrent g F J) :
    CurrentBalance g (electromagnetic g F) (Form.pairing F) J := by
  obtain ⟨closed,eq⟩ := law
  rw [current_iff] at eq ⊢
  intro q i
  let N := fromPaths g
  let t := (bilinear I M (Form.pairing F)).val q
  have e : div (atlas I M |>.patch q).d (N.gamma q) (N.h q) t =
      lower (N.g.val q) ((vectorFields I M J).val q) := funext (eq q)
  have k := div_maxwell_stress (N.metric q) (atlas I M |>.patch q).partials
    (christoffel_compatible (N.metric q) _ (N.two q)) (N.two q) (maxwell_alt F q)
    (homogeneous g F closed q) i
  rw [chartDiv,electromagnetic_components]
  refine k.trans ?_
  exact (congrArg (fun v => cotangentPair (N.h q) v (t i)) e).trans
    (current_force (N.metric q) _ _ _)

end Synthetic.Spacetime
end GR
