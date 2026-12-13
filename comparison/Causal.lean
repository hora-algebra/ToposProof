import comparison.FrameDescent
import comparison.SignTest
import comparison.Covariance

/-! Replace both host-side causal conditions in the first comparison
with the interpreted frame and sign formulas. -/
namespace ToposProof.Gravity.Causal
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime Four
open scoped ContDiff Manifold
noncomputable section

theorem all_reductions {U : GR.Smooth.Domain K} (g : Chart.Array₂ U) :
    Cubical.LorentzChart g ↔
      ∀ (A : Stage) (x : Pt U A) (p : A.ring →+* ℝ), p ∈ A.faces →
        GR.Synthetic.Signature (fun ij => p (character (X := openSpace U) x (g ij.1 ij.2))) := by
  let f := fun ij : K × K => (smoothEquiv U).symm (g ij.1 ij.2)
  have e := face_test (U := U) f GR.Synthetic.Signature
  simp only [f, RingEquiv.apply_symm_apply] at e
  exact e

variable {M : Type} [TopologicalSpace M] [ChartedSpace (K → ℝ) M]
  [IsManifold 𝓘(ℝ, K → ℝ) ∞ M]

def OnCharts (G : (atlas K M).Geometry) : Prop :=
  ∀ p : M, Lorentz.Signature (Chart.gram (U := Chart.area p) (G.g.val p))

theorem charts_iff (G : (atlas K M).Geometry) :
    OnCharts G ↔ Spacetime.LorentzD G :=
  forall_congr' fun p =>
    (Lorentz.signature_metric (G.metric p)).trans (all_reductions _)

def AtlasSignature (G : MetricField (glued K M)) : Prop :=
  OnCharts (metricEquiv K M ((metrics K M).symm G))

theorem signature (G : MetricField (glued K M)) :
    AtlasSignature G ↔ Formal.Lorentz G.val := by
  obtain ⟨g, rfl⟩ := (metrics K M).surjective G
  rw [AtlasSignature, Equiv.symm_apply_apply, charts_iff]
  exact (lorentz_paths g).symm.trans (Formal.lorentz_iff g.val).symm

variable (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor)

/-- The geometry is exhibited on the same charts as the signature, and
the sign of the observer is tested on the entire space, on all plots. -/
def Solutions :=
  {z : MetricField (glued K M) × Formal.Section (glued K M) //
    AtlasSignature z.1 ∧ Order.CrossNegative z.1.val z.2 z.2 ∧ Jet.Presented Λ κ S z.1}

def toJet : Solutions Λ κ S ≃ Jet.Solutions Λ κ S :=
  Equiv.subtypeEquivRight fun z =>
    and_congr (signature z.1) (and_congr (Order.timelike z.1.val z.2) Iff.rfl)

variable (c : Jet.Certified)

def correspondence : SmoothSpacetimes Λ κ S ≃ Solutions Λ κ S :=
  (Jet.correspondence Λ κ S c).trans (toJet Λ κ S).symm

theorem agrees (z : SmoothSpacetimes Λ κ S) :
    Equation.toPlots Λ κ S (Jet.toGlobal Λ κ S c
      (toJet Λ κ S (correspondence Λ κ S c z))) = Formal.correspondence Λ κ S z := by
  rw [correspondence, Equiv.trans_apply, Equiv.apply_symm_apply, Jet.agrees]

def orientation : Setoid (Solutions Λ κ S) :=
  Setoid.comap (toJet Λ κ S) (Setoid.comap (Jet.toGlobal Λ κ S c) (Equation.orientation Λ κ S))

theorem orientation_iff (z w : Solutions Λ κ S) :
    (orientation Λ κ S c).r z w ↔ z.val.1 = w.val.1 ∧
      Order.CrossNegative z.val.1.val z.val.2 w.val.2 :=
  (Equation.orientation_iff Λ κ S (Jet.toGlobal Λ κ S c (toJet Λ κ S z))
    (Jet.toGlobal Λ κ S c (toJet Λ κ S w))).trans
    (and_congr Iff.rfl (Order.coorientation _ _ _).symm)

def oriented : Quotient (smoothOrientation Λ κ S) ≃ Quotient (orientation Λ κ S c) :=
  (Equation.oriented Λ κ S).trans (Quotient.congr
    ((toJet Λ κ S).trans (Jet.toGlobal Λ κ S c)) (fun _ _ => Iff.rfl)).symm

theorem oriented_agrees (z : SmoothSpacetimes Λ κ S) :
    oriented Λ κ S c (Quotient.mk _ z) = Quotient.mk _ (correspondence Λ κ S c z) := rfl

variable {N : Type} [TopologicalSpace N] [ChartedSpace (K → ℝ) N]
  [IsManifold 𝓘(ℝ, K → ℝ) ∞ N]
  (e : LocalEquiv (glued K N) (glued K M))

theorem signature_pull (G : MetricField (glued K M)) :
    AtlasSignature G ↔ AtlasSignature (Equation.changeMetric e G) :=
  (signature G).trans ((Equation.lorentz_map e G).trans (signature _).symm)

theorem sign_pull (G : MetricField (glued K M)) (v w : Formal.Section (glued K M)) :
    Order.CrossNegative G.val v w ↔ Order.CrossNegative (Equation.changeMetric e G).val
      (Equation.changeSection e v) (Equation.changeSection e w) :=
  (Order.coorientation _ _ _).trans ((Equation.cooriented_map e G v w).trans
    (Order.coorientation _ _ _).symm)

def pull : Solutions Λ κ S ≃
    Solutions (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S) :=
  ((Equation.changeMetric e).prodCongr (Equation.changeSection e)).subtypeEquiv fun z =>
    and_congr (signature_pull e z.1)
      (and_congr (sign_pull e z.1 z.2 z.2) (Jet.preserved e Λ κ S c z.1))

theorem pull_agrees (z : Solutions Λ κ S) :
    toJet _ _ _ (pull Λ κ S c e z) = Jet.pull e Λ κ S c (toJet Λ κ S z) := by
  apply Subtype.ext
  rfl

theorem natural (z : SmoothSpacetimes Λ κ S) :
    correspondence _ _ _ c (ordinaryTransfer e Λ κ S z) =
      pull Λ κ S c e (correspondence Λ κ S c z) := by
  apply (toJet _ _ _).injective
  rw [pull_agrees]
  simp only [correspondence, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact Jet.natural e Λ κ S c z

def pullOriented : Quotient (orientation Λ κ S c) ≃
    Quotient (orientation (scalarAlong e Λ) (scalarAlong e κ) (sourceAlong e S) c) := by
  refine Quotient.congr (pull Λ κ S c e) ?_
  intro z w
  rw [orientation_iff, orientation_iff]
  exact and_congr (Equation.changeMetric e).apply_eq_iff_eq.symm
    (sign_pull e z.val.1 z.val.2 w.val.2)

theorem oriented_natural (z : Quotient (smoothOrientation Λ κ S)) :
    oriented _ _ _ c (ordinaryOrientedTransfer e Λ κ S z) =
      pullOriented Λ κ S c e (oriented Λ κ S c z) := by
  induction z using Quotient.inductionOn with
  | _ z => exact congrArg (Quotient.mk _) (natural Λ κ S c e z)

#print axioms signature
#print axioms correspondence
#print axioms agrees
#print axioms orientation_iff
#print axioms oriented_agrees
#print axioms natural
#print axioms oriented_natural
end
end ToposProof.Gravity.Causal
