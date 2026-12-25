import representation.Dynkin
import representation.SplittingCriterion
import representation.TitsFinite

/-! The splitting condition in the topos selects the simply laced Dynkin
diagrams. The condition and its comparison with finite representation type
mention no diagram. The list enters here, from the classification of connected
graphs with a positive Tits form. -/
namespace ToposProof.Representations
open CategoryTheory
open Parallel (VertexFinite Classes)
variable {Q : Type} [Quiver.{0} Q]

theorem Dynkin.IsDynkin.edges (h : Dynkin.IsDynkin Q) (i j : Q) : Finite (i ⟶ j) := by
  obtain ⟨_, _, _, _, _, _, _, ⟨f⟩⟩ := Dynkin.tripod_of_dynkin h
  have : Finite (Arrows Q) := Finite.of_equiv _ f.edge
  exact Finite.of_injective (fun a => (⟨i, j, a⟩ : Arrows Q)) fun _ _ h => edge_eq h

/-- Gabriel's theorem, over an arbitrary field. -/
theorem finite_iff_dynkin (K : Type) [Field K] [Finite Q] [Nonempty Q]
    (conn : ∀ i j : Q, Relation.EqvGen (fun i j => Nonempty (i ⟶ j)) i j) :
    Finite (Classes K Q) ↔ Dynkin.IsDynkin Q := by
  have := Fintype.ofFinite Q
  rw [finite_iff_tits]
  constructor
  · rintro ⟨_, p⟩
    exact (Dynkin.titsPositive_iff_dynkin conn).mp p
  · intro h
    have := h.edges
    exact ⟨h.edges, (Dynkin.titsPositive_iff_dynkin conn).mpr h⟩

/-- Every self-extension of an indecomposable space in the topos has a global
section exactly when the underlying graph is a simply laced Dynkin diagram. -/
theorem splits_iff_dynkin (K : Type) [Field K] [Finite Q] [Nonempty Q]
    (conn : ∀ i j : Q, Relation.EqvGen (fun i j => Nonempty (i ⟶ j)) i j) :
    (∀ X : Internal K (pathSite Q), VertexFinite (readDiagram X) → Indecomposable X →
      ∀ (Y : Internal K (pathSite Q)) (ι : X ⟶ Y) (p : Y ⟶ X),
        Internal.Exact ι p → Internal.SplitsGlobally p) ↔ Dynkin.IsDynkin Q :=
  (finite_iff_internal_splits K Q).symm.trans (finite_iff_dynkin K conn)

#print axioms finite_iff_dynkin
#print axioms splits_iff_dynkin
end ToposProof.Representations
