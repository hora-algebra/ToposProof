import GR.Stationary
import GR.LorentzDensity
import GR.SheafEinstein

/-!
# Hilbert stationarity on a synthetic spacetime

A positive volume density is constructed in every chart, with no
global orientation required. Testing every contained box with the
first boundary jet fixed characterizes the intrinsic field equation
and the sheaf equation on plots.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth Fan Cubical
open scoped ContDiff _root_.Manifold
universe u

def SymmetricPairing {X : Space.{u}} (T : Bilinear X) : Prop :=
  ∀ (A : Stage) (x : X.obj A) (v w : TangentAt X x),
    Bilinear.value T v w = Bilinear.value T w v

namespace Spacetime
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]

theorem symmetric_components (T : Bilinear (glued Four M)) :
    SymmetricPairing T ↔ ∀ p i j,
      (bilinear Four M T).val p i j = (bilinear Four M T).val p j i := by
  constructor
  · intro s p i j
    let U := Chart p
    let x : Here Four p (chartStage U) := genericPoint U
    let F := localFrame x
    have e := s _ ((into Four p).app x) (F.basis.symm (axis i)) (F.basis.symm (axis j))
    rw [local_gram,local_gram] at e
    change PerfectPairing.gram _ (F.basis _) (F.basis _) =
      PerfectPairing.gram _ (F.basis _) (F.basis _) at e
    simp only [Equiv.apply_symm_apply,PerfectPairing.components] at e
    apply (smoothEquiv U).symm.injective
    exact e
  · intro e A y v w
    obtain ⟨p,x,rfl⟩ := representatives y
    rw [local_gram,local_gram]
    exact PerfectPairing.symmetric _ (fun i j =>
      congrArg (character (X:=chartSpace Four p) x) (e p i j)) _ _

theorem chart_signature (N : (atlas Four M).Geometry) (h : LorentzD N) (p : M) :
    LorentzChart (U:=Chart p) (N.g.val p) :=
  fun x => h p (chartStage (Chart p)) (genericPoint (Chart p)) (eval x) ⟨x,rfl⟩

def LocalStationarity (N : (atlas Four M).Geometry) (h : LorentzD N)
    (Λ κ : (atlas Four M).Scalar) (T : (atlas Four M).Tensor) : Prop :=
  ∀ p, Stationary (U:=Chart p) (N.g.val p) (N.h p) (T.val p)
    (N.half p) (Λ.val p) (κ.val p) (positiveDensity (chart_signature N h p))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem loop_stationary (N : (atlas Four M).Geometry) (h : LorentzD N)
    (Λ κ : (atlas Four M).Scalar) (T : (atlas Four M).Tensor)
    (sym : ∀ p i j, T.val p i j = T.val p j i) :
    LoopEquation N Λ κ T ↔ LocalStationarity N h Λ κ T := by
  rw [LoopEquation,N.loop_field_iff,N.field_iff]
  exact forall_congr' fun p => field_iff_stationary (n:=3) (U:=Chart p)
    (g:=N.g.val p) (h:=N.h p) (half:=N.half p) (ρ:=positiveDensity (chart_signature N h p))
    (N.metric p) (N.two p)
    (density_square (chart_signature N h p)) (Λ.val p) (κ.val p) (T.val p) (sym p)

variable (g : MetricTensor (glued Four M)) (h : LorentzSignature g.val)
  (Λ κ : Scalar (glued Four M)) (T : Bilinear (glued Four M))

def HilbertStationary (g : MetricTensor (glued Four M)) (h : LorentzSignature g.val)
    (Λ κ : Scalar (glued Four M)) (T : Bilinear (glued Four M)) : Prop :=
  LocalStationarity (fromPaths g) ((lorentz_paths g).mp h)
    (globalScalars Four M Λ) (globalScalars Four M κ) (bilinear Four M T)

theorem einstein_stationary (sym : SymmetricPairing T) :
    Einstein g Λ κ T ↔ HilbertStationary g h Λ κ T :=
  (intrinsic_loop g Λ κ T).trans
    (loop_stationary _ _ _ _ _ ((symmetric_components T).mp sym))

theorem plot_stationary (sym : SymmetricPairing T) :
    Formal.Einstein (Formal.metrics Four M g) (Formal.functionOf Λ) (Formal.functionOf κ)
      (Formal.tensorOf T) ↔ HilbertStationary g h Λ κ T :=
  (Formal.einstein_iff g Λ κ T).trans (einstein_stationary g h Λ κ T sym)

end Spacetime
end GR.Synthetic
