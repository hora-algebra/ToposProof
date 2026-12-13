import metatheory.Actions

/-! Internal existence without a global section, in the topos of ℤ-actions. -/

namespace ToposProof.Actions
open Base

abbrev integers : Group where
  Carrier := Int
  unit := 0
  mul := Int.add
  inv := Int.neg
  unit_mul := Int.zero_add
  mul_unit := Int.add_zero
  assoc := Int.add_assoc
  inv_unit := rfl
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg
  inv_product g h := by change -(g + h) = -h + -g; omega

theorem point_cover {G : Group} (X : Action G) (x : X.Carrier) :
    Epi ((category G).bang X) := by
  intro B s t h
  apply Map.ext
  intro y
  cases y
  exact congrArg (fun f : Map X B => f.run x) h

theorem inhabited {G : Group} (X : Action G) (x : X.Carrier) :
    Holds (E := category G) (X := (category G).one)
      (existsP (E := category G) (X := (category G).one) (A := X) ((category G).trueAt _)) := by
  apply (hold_exists _).mpr
  exact ⟨X, _, point_cover X x, (category G).ident X, comp_true _⟩

theorem no_point : ¬ Nonempty (Map (trivial integers Unit) (regular integers)) := by
  rintro ⟨f⟩
  have h := f.natural 1 ()
  change f.run () = 1 + (f.run () : Int) at h
  exact (show ∀ n : Int, n ≠ 1 + n by intro n; omega) _ h

abbrev translationModel : Model (category integers) := ⟨fun _ => regular integers⟩

def inhabitedFormula : Form [] :=
  .bind (.ex (a := .atom 0)) (.lit .top)

/-- In this model the existential is true while the type of potential
global witnesses is empty. -/
theorem local_not_global :
    Holds (E := category integers) (X := translationModel.context [])
      (translationModel.denote inhabitedFormula) ∧
    ¬ Nonempty ((category integers).Hom (category integers).one
      (translationModel.obj (.atom 0))) :=
  ⟨inhabited (regular integers) 0, no_point⟩

#print axioms actionTopos
#print axioms local_not_global
end ToposProof.Actions
