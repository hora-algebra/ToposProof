import representation.Transfer
import representation.Classification
import representation.Pencil

/-! The same two tests on the category of interpretations of the
ToposProof signature, using categorical isomorphism on that side. -/
namespace ToposProof.Representations.Parallel
open CategoryTheory
noncomputable section
variable {K : Type} [Field K]

theorem model_single (X : Internal K (pathSite (Vertex Unit))) :
    Indecomposable X ↔ ∃! s, Nonempty (X ≅ realize (standard K s)) := by
  simp only [diagram_iso, read_indec X, three_classes]

theorem model_parallel (a b : K) :
    Indecomposable (realize (pencil a)) ∧
    (Nonempty (realize (pencil a) ≅ realize (pencil b)) ↔ a = b) := by
  refine ⟨(realize_indec _).mp (pencil_indec a), ?_⟩
  rw [diagram_iso]
  let d := (quiverEquivalence K (Vertex Bool)).counitIso.app (pencil a)
  exact ⟨fun ⟨e⟩ => pencil_iso.mp ⟨d.symm ≪≫ e⟩, fun h => h ▸ ⟨d⟩⟩

#print axioms model_single
#print axioms model_parallel
end
end ToposProof.Representations.Parallel
