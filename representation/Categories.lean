import representation.Models
import Mathlib.CategoryTheory.Equivalence

/-! Equivalence with the category of vector-valued presheaves.
An object on the internal side is an interpretation of the symbols
satisfying the field and module formulas. -/
namespace ToposProof.Representations
open CategoryTheory
noncomputable section

variable {K : Type} [Field K] {C : Small.{0}}

namespace Linear

theorem Hom.ext {A B : Linear K C} {f g : Hom A B}
    (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  cases f
  cases g
  congr
  exact funext fun i => LinearMap.ext (h i)

instance : Category (Linear K C) where
  Hom := Hom
  id _ := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨fun i => (g.app i).comp (f.app i), by
    intro i j u x
    exact (congrArg (g.app i) (f.natural u x)).trans (g.natural u _)⟩
  id_comp _ := Hom.ext fun _ _ => rfl
  comp_id _ := Hom.ext fun _ _ => rfl
  assoc _ _ _ := Hom.ext fun _ _ => rfl

end Linear

namespace Internal

instance : Category (Internal K C) where
  Hom := Hom
  id A := ⟨Presheaf.ident A.space, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  comp f g := {
    map := Presheaf.comp f.map g.map
    add := fun i x y => (congrArg g.map.app (f.add i x y)).trans (g.add i _ _)
    scale := fun i a x => (congrArg g.map.app (f.scale i a x)).trans (g.scale i a _) }
  id_comp _ := Hom.ext fun _ _ => rfl
  comp_id _ := Hom.ext fun _ _ => rfl
  assoc _ _ _ := Hom.ext fun _ _ => rfl

end Internal

variable (K C)

def forgetSyntax : Internal K C ⥤ Linear K C where
  obj := Internal.fibres
  map f := Internal.Hom.fibres f
  map_id _ := Linear.Hom.ext fun _ _ => rfl
  map_comp _ _ := Linear.Hom.ext fun _ _ => rfl

def interpret : Linear K C ⥤ Internal K C where
  obj := Linear.internal
  map f := Linear.Hom.internal f
  map_id _ := Internal.Hom.ext fun _ _ => rfl
  map_comp _ _ := Internal.Hom.ext fun _ _ => rfl

def internalUnit (A : Internal K C) : A ≅ A.fibres.internal where
  hom := ⟨Presheaf.ident A.space, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  inv := ⟨Presheaf.ident A.space, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  hom_inv_id := Internal.Hom.ext fun _ _ => rfl
  inv_hom_id := Internal.Hom.ext fun _ _ => rfl

def linearCounit (A : Linear K C) : A.internal.fibres ≅ A where
  hom := ⟨fun _ => ⟨⟨fun x => x, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  inv := ⟨fun _ => ⟨⟨fun x => x, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  hom_inv_id := Linear.Hom.ext fun _ _ => rfl
  inv_hom_id := Linear.Hom.ext fun _ _ => rfl

def internalEquivalence : Internal K C ≌ Linear K C where
  functor := forgetSyntax K C
  inverse := interpret K C
  unitIso := NatIso.ofComponents (internalUnit K C) (fun _ => Internal.Hom.ext fun _ _ => rfl)
  counitIso := NatIso.ofComponents (linearCounit K C) (fun _ => Linear.Hom.ext fun _ _ => rfl)
  functor_unitIso_comp _ := Linear.Hom.ext fun _ _ => rfl

#print axioms internalEquivalence
end
end ToposProof.Representations
