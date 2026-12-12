import GR.JointVariation
import GR.EinsteinMaxwell
import GR.ExactDirections

/-!
# Testing one action along a simultaneous variation

Compute the full dual-valued functional on g + ε δg and F + ε dB.
Its constant coefficient recovers the original real integral. Its
tangent coefficient is additive in the two independent directions.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth GR.Variation TrivSqZeroExt
open scoped DualNumber
variable {n : ℕ} {U : Domain (Fin (n+1))} {g h K : Fin (n+1) → Fin (n+1) → Functions U}
  {half ρ κ : Functions U}

def jointAction (w : Window U) (l : Lift g h ρ K) (F : Fin (n+1) → Fin (n+1) → Functions U)
    (half Λ κ : Functions U) (B : Form (openSpace U) 1) : ℝ[ε] :=
  w.integrateDual (l.lagrangian Synthetic.diff half Λ -
    electromagneticCost (raised h K) (raised F (Form.entries (Form.exterior B)))
      (inl half) (inl κ) l.z)

theorem joint_base (w : Window U) (l : Lift g h ρ K)
    (F : Fin (n+1) → Fin (n+1) → Functions U) (half Λ κ : Functions U)
    (B : Form (openSpace U) 1) :
    (jointAction w l F half Λ κ B).fst = combined w g h F half Λ κ ρ := by
  unfold jointAction
  change w.integrate (TrivSqZeroExt.fst (_ - _)) = _
  rw [fst_sub,map_sub,l.lagrangian_base,electromagneticCost,
    fst_mul,fst_mul,fst_mul,fst_inl,fst_inl,l.density,kinetic_joint_base]
  rfl

theorem joint_first (w : Window U) (l : Lift g h ρ K)
    (F : Fin (n+1) → Fin (n+1) → Functions U) (half Λ κ : Functions U)
    (B : Form (openSpace U) 1) :
    (jointAction w l F half Λ κ B).snd = (metricAction w l F half Λ κ).snd +
      (fieldAction w g h F half Λ κ ρ B.coefficients).snd := by
  rw [jointAction,Form.derivative_entries,metricAction,fieldAction,snd_sub,snd_sub,snd_inl]
  change w.integrate (TrivSqZeroExt.snd (_ - _)) = _
  rw [snd_sub,cost_joint,map_sub,map_add,sub_add_eq_sub_sub,sub_eq_add_neg _ (w.integrate
    (potentialCost Synthetic.diff h F half κ ρ B.coefficients).snd),zero_sub]
  rfl

def JointStationary (g h F : Fin (n+1) → Fin (n+1) → Functions U)
    (half Λ κ ρ : Functions U) : Prop :=
  ∀ (w : Window U) (K : Fin (n+1) → Fin (n+1) → Functions U),
    (∀ i j, K i j = K j i) → FixedJet w K → ∀ (l : Lift g h ρ K)
    (B : Form (openSpace U) 1), FixedBoundary w B.coefficients →
      (jointAction w l F half Λ κ B).snd = 0

theorem joint_split (m : Metric g h) (two : half + half = 1)
    (det : ρ^2 = -(Matrix.of g).det) (ck : ∀ i, Synthetic.diff i κ = 0)
    (F : Fin (n+1) → Fin (n+1) → Functions U) (alt : ∀ i j, F i j = -F j i)
    (Λ : Functions U) :
    JointStationary g h F half Λ κ ρ ↔
      MetricStationary g h F half Λ κ ρ ∧ FieldStationary g h F half Λ κ ρ := by
  have z (w : Window U) : FixedBoundary w 0 := fun x _ i => map_zero _
  have f (w : Window U) : (fieldAction w g h F half Λ κ ρ 0).snd = 0 := by
    have e := field_fixed w m two det ck F alt Λ _ (z w)
    have u : PerfectPairing.lower g 0 = 0 := by funext i; simp [PerfectPairing.lower]
    simpa only [u,PerfectPairing.form,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
      mul_zero,map_zero] using e
  constructor
  · intro law
    have metric : MetricStationary g h F half Λ κ ρ := by
      intro w K sk fixed l
      have p := law w K sk fixed l (Form.oneForm 0) (by rw [Form.oneForm_read];exact z w)
      rwa [joint_first,Form.oneForm_read,f,add_zero] at p
    refine ⟨metric,?_⟩
    intro w B fixed
    have sk : ∀ i j : Fin (n+1), (0 : Functions U) = 0 := fun _ _ => rfl
    obtain ⟨l⟩ := exists_lift m two det (K:=0) sk
    have k : FixedJet w 0 := by
      intro x _
      simp only [Pi.zero_apply,diff_partial.zero,map_zero,implies_true,and_self]
    have p := law w 0 sk k l (Form.oneForm B) (by rw [Form.oneForm_read];exact fixed)
    rwa [joint_first,Form.oneForm_read,metric w 0 sk k l,zero_add] at p
  · rintro ⟨metric,field⟩ w K sk fixed l B b
    rw [joint_first,metric w K sk fixed l,field w B.coefficients b,zero_add]

end GR.Synthetic.Cubical

namespace GR.Synthetic.Spacetime
open Cubical
open scoped ContDiff Manifold
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]
  (g : MetricTensor (glued Four M)) (h : LorentzSignature g.val)
  (F : Form (glued Four M) 2) (Λ κ : Scalar (glued Four M))

def Critical (g : MetricTensor (glued Four M)) (h : LorentzSignature g.val)
    (F : Form (glued Four M) 2) (Λ κ : Scalar (glued Four M)) : Prop :=
  Form.globalD F = Form.zero _ 3 ∧
    ∀ q, let N := fromPaths g
         let ρ := positiveDensity (chart_signature N ((lorentz_paths g).mp h) q)
         JointStationary (U:=Chart q) (N.g.val q) (N.h q)
           (Form.entries (Form.chart F q)) (N.half q)
           ((globalScalars Four M Λ).val q) ((globalScalars Four M κ).val q) ρ

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
theorem einstein_maxwell_critical (ck : InfinitesimallyConstant κ) (uk : IsUnit κ) :
    EinsteinMaxwell g F Λ κ ↔ Critical g h F Λ κ := by
  rw [coupled_stationary g h F Λ κ ck uk,CoupledStationary,Critical]
  refine and_congr_right fun _ => forall_congr' fun q => ?_
  let N := fromPaths g
  let s := chart_signature N ((lorentz_paths g).mp h) q
  exact (joint_split (n:=3) (U:=Chart q) (g:=N.g.val q) (h:=N.h q)
    (half:=N.half q) (ρ:=positiveDensity s) (κ:=restrict (into Four q) κ)
    (N.metric q) (N.two q) (density_square s) (constant_local ck q)
    (Form.entries (Form.chart F q)) (Form.entries_skew (Form.chart F q))
    ((globalScalars Four M Λ).val q)).symm

end GR.Synthetic.Spacetime
