import representation.Biprod
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-! Comparison of external indecomposables across a category equivalence.
In particular the category of interpretations of the internal axioms
gets binary biproducts, so the same definition applies on both sides. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits
noncomputable section

namespace Transfer
universe u v u' v'
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]

theorem preserves (e : C ≌ D) : PreservesBinaryBiproducts e.functor where
  preserves {X Y} := {
    preserves := by
      intro b h
      exact ⟨⟨mapIsLimitOfPreservesOfIsLimit e.functor b.fst b.snd h.isLimit,
        mapIsColimitOfPreservesOfIsColimit e.functor b.inl b.inr h.isColimit⟩⟩ }

theorem binary (e : C ≌ D) [HasBinaryBiproducts D] : HasBinaryBiproducts C := by
  have : PreservesBinaryBiproducts e.inverse := preserves e.symm
  constructor
  intro X Y
  let d := getBinaryBiproductData (e.inverse.obj (e.functor.obj X))
    (e.inverse.obj (e.functor.obj Y))
  exact HasBinaryBiproduct.mk (d.ofIso (e.unitIso.app X).symm (e.unitIso.app Y).symm)

theorem zero (e : C ≌ D) (X : C) : IsZero (e.functor.obj X) ↔ IsZero X := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, ← e.functor.map_id,
    e.functor.map_eq_zero_iff]

variable [HasBinaryBiproducts C] [HasBinaryBiproducts D]

theorem reflects (e : C ≌ D) {X : C} (h : Indecomposable (e.functor.obj X)) :
    Indecomposable X := by
  have : PreservesBinaryBiproducts e.functor := preserves e
  refine ⟨fun a => h.1 ((zero e X).mpr a), ?_⟩
  intro Y Z d
  have iso := e.functor.mapIso d ≪≫ e.functor.mapBiprod Y Z
  exact (h.2 _ _ iso).imp (zero e Y).mp (zero e Z).mp

theorem indecomposable (e : C ≌ D) (X : C) :
    Indecomposable X ↔ Indecomposable (e.functor.obj X) := by
  refine ⟨fun h => reflects e.symm ?_, reflects e⟩
  let d := e.unitIso.app X
  exact ⟨fun k => h.1 (k.of_iso d), fun Y Z t => h.2 Y Z (d ≪≫ t)⟩

end Transfer

variable {K Q : Type} [Field K] [Quiver.{0} Q]

instance : HasZeroMorphisms (Internal K (pathSite Q)) :=
  (quiverEquivalence K Q).fullyFaithfulFunctor.hasZeroMorphisms

instance : HasBinaryBiproducts (Internal K (pathSite Q)) :=
  Transfer.binary (quiverEquivalence K Q)

abbrev readDiagram (X : Internal K (pathSite Q)) : OppRep K Q :=
  (quiverEquivalence K Q).functor.obj X

abbrev realize (A : OppRep K Q) : Internal K (pathSite Q) :=
  (quiverEquivalence K Q).inverse.obj A

theorem read_indec (X : Internal K (pathSite Q)) :
    Indecomposable X ↔ Indecomposable (readDiagram X) :=
  Transfer.indecomposable (quiverEquivalence K Q) X

theorem realize_indec (A : OppRep K Q) :
    Indecomposable A ↔ Indecomposable (realize A) :=
  Transfer.indecomposable (quiverEquivalence K Q).symm A

theorem diagram_iso (X : Internal K (pathSite Q)) (A : OppRep K Q) :
    Nonempty (X ≅ realize A) ↔ Nonempty (readDiagram X ≅ A) := by
  let e := quiverEquivalence K Q
  exact ⟨fun ⟨d⟩ => ⟨e.functor.mapIso d ≪≫ e.counitIso.app A⟩,
    fun ⟨d⟩ => ⟨e.unitIso.app X ≪≫ e.inverse.mapIso d⟩⟩

#print axioms read_indec
#print axioms realize_indec
end
end ToposProof.Representations
