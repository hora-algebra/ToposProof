import representation.ArrowNotFree
import representation.GroupEquivalence
import representation.LocalFreeCollapse
import representation.PrimitiveFormula
import representation.SignLocal

/-! Checks connecting the formulas with their uses. Codes with invertible
restrictions are the locally finite free ones. Internal nonvanishing is
tested after restriction, and distinguishes `K → 0` from `0 → K`. The sign
example is restated in the category of representations. -/
namespace ToposProof.Representations
open CategoryTheory Presheaf Base Model Parallel Vertex
noncomputable section
variable {K : Type} [Field K] {C : Small.{0}} {i : C.Obj}

/-- Over a stage, a finite-dimensional space has invertible restrictions
exactly when it has an internal basis of some length. -/
theorem rigid_iff_free (A : Linear K (slice C i)) (fin : ∀ x, Module.Finite K (A.space.obj x)) :
    A.Rigid ↔ ∃ n, Holds (eval (FiniteSyntax.finiteFree n) A.symbols.ops) := by
  constructor
  · intro h
    refine ⟨Module.finrank K (A.space.obj ⟨i, C.id i⟩), (A.finiteFree_iff_rank _).mpr
      ⟨fun x => ⟨fin x, ?_⟩, fun _ _ u => h u⟩⟩
    let t : (slice C i).Hom x ⟨i, C.id i⟩ := ⟨x.2, C.comp_id _⟩
    exact (LinearEquiv.ofBijective (A.res t) (h t)).finrank_eq.symm
  · rintro ⟨n, h⟩ i j u
    exact ((A.finiteFree_iff_rank n).mp h).2 _ _ u

theorem left_vanishes (K : Type) [Field K] :
    ¬ Holds (eval FiniteSyntax.nonzero (L K).object.symbols.ops) := by
  rw [Linear.nonzero_iff]
  intro h
  obtain ⟨j, u, x, hx⟩ := h target
  obtain ⟨rfl, -⟩ := into_target u
  exact hx (Subsingleton.elim (α := PUnit) _ _)

theorem right_nonzero (K : Type) [Field K] :
    Holds (eval FiniteSyntax.nonzero (R K).object.symbols.ops) := by
  rw [Linear.nonzero_iff]
  rintro (_|_)
  · exact ⟨target, (edge ()).toPath, (show K from 1), one_ne_zero (α := K)⟩
  · exact ⟨target, .nil, (show K from 1), one_ne_zero (α := K)⟩

theorem sign_rep : ¬ Nonempty (Rep.of (trivialLine ℂ) ≅ Rep.of (signLine ℂ)) :=
  fun ⟨d⟩ => sign_internal_not_global.2.1 ⟨(fromRep ℂ C₂).mapIso d⟩

#print axioms rigid_iff_free
#print axioms left_vanishes
#print axioms right_nonzero
#print axioms sign_rep
end
end ToposProof.Representations
