import GR.FieldStationary
import GR.MaxwellPaths

/-!
# Coupled Einstein–Maxwell equations from one action

For a closed two-form the metric and exact field variations of the same
local action give the two dynamical equations. The homogeneous Maxwell
equation is imposed on the space of admissible fields. A global
potential is not assumed.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth Cubical
open scoped ContDiff _root_.Manifold
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]
  (g : MetricTensor (glued Four M)) (h : LorentzSignature g.val)
  (F : Form (glued Four M) 2) (Λ κ : Scalar (glued Four M))

def EinsteinMaxwell : Prop := Einstein g Λ κ (electromagnetic g F) ∧ SourceFree g F

def CoupledStationary (g : MetricTensor (glued Four M)) (h : LorentzSignature g.val)
    (F : Form (glued Four M) 2) (Λ κ : Scalar (glued Four M)) : Prop :=
  Form.globalD F = Form.zero _ 3 ∧
    ∀ q, let N := fromPaths g
         let ρ := positiveDensity (chart_signature N ((lorentz_paths g).mp h) q)
         let B := (bilinear Four M (Form.pairing F)).val q
         let l := (globalScalars Four M Λ).val q
         let k := (globalScalars Four M κ).val q
         MetricStationary (U:=Chart q) (N.g.val q) (N.h q) B (N.half q) l k ρ ∧
         FieldStationary (U:=Chart q) (N.g.val q) (N.h q) B (N.half q) l k ρ

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
theorem coupled_stationary (ck : InfinitesimallyConstant κ) (uk : IsUnit κ) :
    EinsteinMaxwell g F Λ κ ↔ CoupledStationary g h F Λ κ := by
  rw [EinsteinMaxwell,intrinsic_loop,SourceFree,conserved_iff,CoupledStationary,
    and_left_comm,LoopEquation,(fromPaths g).loop_field_iff,(fromPaths g).field_iff,← forall_and]
  refine and_congr_right fun _ => forall_congr' fun q => ?_
  rw [electromagnetic_components]
  let N := fromPaths g
  let s := chart_signature N ((lorentz_paths g).mp h) q
  exact coupled_iff (n:=3) (U:=Chart q) (g:=N.g.val q) (h:=N.h q)
    (half:=N.half q) (ρ:=positiveDensity s) (κ:=restrict (into Four q) κ)
    (N.metric q) (N.two q) (density_square s) (constant_local ck q)
    (uk.map (restrict (into Four q))) ((bilinear Four M (Form.pairing F)).val q)
    (maxwell_alt F q) ((globalScalars Four M Λ).val q)

theorem stationary_plots (ck : InfinitesimallyConstant κ) (uk : IsUnit κ) :
    (Formal.Einstein (Formal.metrics Four M g) (Formal.functionOf Λ) (Formal.functionOf κ)
      (Formal.tensorOf (electromagnetic g F)) ∧ SourceFree g F) ↔
    CoupledStationary g h F Λ κ := by
  rw [Formal.einstein_iff]
  exact coupled_stationary g h F Λ κ ck uk

end GR.Synthetic.Spacetime
