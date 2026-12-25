import comparison.FamilyDiffeo
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Smooth open embeddings between four-manifolds, in particular copies of ℝ⁴
inside a manifold M. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Spacetime
open scoped ContDiff Manifold
noncomputable section

variable {L M N : Type} [TopologicalSpace L] [ChartedSpace (Label → ℝ) L]
  [TopologicalSpace M] [ChartedSpace (Label → ℝ) M]
  [TopologicalSpace N] [ChartedSpace (Label → ℝ) N]

/-- A smooth open embedding: an injective local diffeomorphism. -/
def Embeds (φ : N → M) : Prop :=
  IsLocalDiffeomorph 𝓘(ℝ, Label → ℝ) 𝓘(ℝ, Label → ℝ) ∞ φ ∧ Function.Injective φ

theorem Embeds.comp {φ : N → M} {ψ : L → N} (h : Embeds φ) (k : Embeds ψ) :
    Embeds (φ ∘ ψ) :=
  ⟨fun x => (k.1 x).comp 𝓘(ℝ, Label → ℝ) M (h.1 (ψ x)), h.2.comp k.2⟩

theorem Embeds.diffeomorph (e : N ≃ₘ⟮𝓘(ℝ, Label → ℝ), 𝓘(ℝ, Label → ℝ)⟯ M) : Embeds e :=
  ⟨e.isLocalDiffeomorph, e.injective⟩

variable (M) in
/-- Copies of ℝ⁴ embedded as open subsets of M. -/
abbrev Placement := {φ : Spacetime → M // Embeds φ}

/-- Restrict a placement along an open embedding of ℝ⁴ into itself. -/
def Placement.pre (φ : Placement M) (ψ : Placement Spacetime) : Placement M :=
  ⟨φ.val ∘ ψ.val, φ.property.comp ψ.property⟩

/-- Move a placement by an open embedding of manifolds. -/
def Placement.post {f : N → M} (h : Embeds f) (φ : Placement N) : Placement M :=
  ⟨f ∘ φ.val, h.comp φ.property⟩

end
end ToposProof.Gravity.Families
