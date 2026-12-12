import GR.AtlasVector
import GR.SyntheticManifold
import GR.Causal

/-!
# Lorentz signature and observers on smooth synthetic spacetimes

A strict inequality or signature is tested on the real reductions of
every generalized point. No linear order on a nilpotent ring is used.
An observer is one matching smooth timelike field. Its normalization is
irrelevant to the choice of future cone.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth
open scoped ContDiff Manifold

variable {I : Type} [Fintype I] {U : Domain I}

theorem face_test {K : Type} (f : K → Fn U) (Q : (K → ℝ) → Prop) :
    (∀ x : Point U, Q (fun i => eval x (f i))) ↔
    (∀ (A : Stage) (x : Pt U A) (p : A.ring →+* ℝ), p ∈ A.faces →
      Q (fun i => p ((smoothEquiv U (f i)).val A x))) := by
  constructor
  · intro h A x p hp
    simp only [smooth_eval, A.reduce _ p hp]
    exact h _
  · intro h x
    have e := h (chartStage U) (genericPoint U) (eval x) ⟨x,rfl⟩
    change Q (fun i => eval x ((chartStage U).act (generic U) (f i))) at e
    exact Eq.mp (congrArg Q (funext fun i => congrArg (eval x) (act_generic (f i)))) e

abbrev Four := Fin 4

def minkowski (v w : Four → ℝ) : ℝ :=
  -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3

def Signature (b : Four × Four → ℝ) : Prop :=
  ∃ E : (Four → ℝ) ≃ₗ[ℝ] (Four → ℝ), ∀ u v,
    ∑ i, ∑ j, E u i * E v j * b (i,j) = minkowski u v

namespace Spacetime
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]

abbrev Chart (p : M) := Smooth.Manifold.patch Four p
abbrev Ordinary (M : Type*) [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M] := classicalAtlas Four M

def Lorentz (g : (Ordinary M).Geometry) : Prop :=
  ∀ (q : M) (x : Point (Chart q)), Signature (fun ij => eval x (g.g.val q ij.1 ij.2))

def LorentzD (g : (atlas Four M).Geometry) : Prop :=
  ∀ (q : M) (A : Stage) (x : Pt (Chart q) A) (p : A.ring →+* ℝ), p ∈ A.faces →
    Signature (fun ij => p (character (X:=openSpace (Chart q)) x (g.g.val q ij.1 ij.2)))

def Timelike (g : (Ordinary M).Geometry) (z : (Ordinary M).Vector) : Prop :=
  ∀ (q : M) (x : Point (Chart q)), eval x ((Atlas.pair g.g z z).val q) < 0

def TimelikeD (g : (atlas Four M).Geometry) (z : (atlas Four M).Vector) : Prop :=
  ∀ (q : M) (A : Stage) (x : Pt (Chart q) A) (p : A.ring →+* ℝ), p ∈ A.faces →
    p (character (X:=openSpace (Chart q)) x ((Atlas.pair g.g z z).val q)) < 0

set_option maxHeartbeats 1200000 in
theorem lorentz_iff (g : (Ordinary M).Geometry) :
    Lorentz g ↔ LorentzD ((presentation Four M).geometry g) :=
  forall_congr' fun q =>
    face_test (K:=Four × Four) (U:=Chart q) (fun ij => g.g.val q ij.1 ij.2) Signature

theorem timelike_iff (g : (Ordinary M).Geometry) (z : (Ordinary M).Vector) :
    let P := presentation Four M
    Timelike g z ↔ TimelikeD (P.geometry g) (P.vector z) := by
  intro P
  unfold TimelikeD
  change _ ↔ ∀ (q : M) (A : Stage) (x : Pt (Chart q) A) (p : A.ring →+* ℝ), p ∈ A.faces →
    p (character (X:=openSpace (Chart q)) x
      ((Atlas.pair (P.tensor g.g) (P.vector z) (P.vector z)).val q)) < 0
  rw [P.preserve_pair]
  exact forall_congr' fun q =>
    face_test (U:=Chart q) (fun _ : Unit => (Atlas.pair g.g z z).val q) (fun f => f () < 0)

theorem time_orientable (g : (Ordinary M).Geometry) :
    (∃ z, Timelike g z) ↔ ∃ z, TimelikeD ((presentation Four M).geometry g) z := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨_, (timelike_iff g z).mp h⟩
  · rintro ⟨z,h⟩
    obtain ⟨v,rfl⟩ := (presentation Four M).vector.surjective z
    exact ⟨v, (timelike_iff g v).mpr h⟩

/-- Bijection including the choice of global time observer, for fixed source. -/
def observedSolutions (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor) :
    let P := presentation Four M
    {y : (Ordinary M).Geometry × (Ordinary M).Vector //
      Lorentz y.1 ∧ Timelike y.1 y.2 ∧ y.1.einsteinTensor Λ = (Ordinary M).scale κ S} ≃
    {y : (atlas Four M).Geometry × (atlas Four M).Vector //
      LorentzD y.1 ∧ TimelikeD y.1 y.2 ∧
      LoopEquation y.1 (P.scalar Λ) (P.scalar κ) (P.tensor S)} :=
  let P := presentation Four M
  (P.geometry.prodCongr P.vector).subtypeEquiv fun y =>
    and_congr (lorentz_iff y.1) (and_congr (timelike_iff y.1 y.2) (equivalence y.1 Λ κ S))

end Spacetime
end GR.Synthetic
