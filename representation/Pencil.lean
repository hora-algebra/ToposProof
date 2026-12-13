import representation.Standard

/-! The family (1, a) for two parallel arrows. -/
namespace ToposProof.Representations.Parallel
open CategoryTheory Vertex
noncomputable section
variable {K : Type} [Field K]

def arrows (a : K) : Bool → K →ₗ[K] K
  | false => LinearMap.id
  | true => a • LinearMap.id

abbrev pencil (a : K) := diagram (arrows a)

theorem pencil_finite (a : K) : VertexFinite (pencil a) := by
  rintro (_|_) <;> exact (inferInstance : Module.Finite K K)

theorem pencil_indec (a : K) : Indecomposable (pencil a) :=
  has_identity (arrows a) false rfl

theorem pencil_iso {a b : K} : Nonempty (pencil a ≅ pencil b) ↔ a = b := by
  refine ⟨?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  rintro ⟨d⟩
  let s : K →ₗ[K] K := d.hom.app source
  let t : K →ₗ[K] K := d.hom.app target
  have h : s 1 ≠ 0 := vertex_nonzero d source (one_ne_zero (α := K))
  have fst : t 1 = s 1 := d.hom.commute (edge false) (1 : K)
  have snd : t (a * 1) = b * s 1 := d.hom.commute (edge true) (1 : K)
  rw [mul_one, scalar, fst] at snd
  exact mul_right_cancel₀ h snd

theorem complex_parallel :
    (∀ a : ℂ, VertexFinite (pencil a) ∧ Indecomposable (pencil a)) ∧
    ∀ a b : ℂ, Nonempty (pencil a ≅ pencil b) ↔ a = b :=
  ⟨fun a => ⟨pencil_finite a, pencil_indec a⟩, fun _ _ => pencil_iso⟩

#print axioms complex_parallel
end
end ToposProof.Representations.Parallel
