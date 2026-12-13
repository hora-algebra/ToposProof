import metatheory.LocalWitness
import representation.Shear

/-! A nonempty object of complements which admits no global point.
Both the direct action model and its one-object presheaf presentation
are tested. -/
namespace ToposProof.Representations.Shear
open Base
noncomputable section

abbrev Complements := { W : Submodule ℂ Plane // IsCompl axis W }

def graph (a : ℂ) : Complements := ⟨line a, line_complement a⟩

theorem parametrization : Function.Bijective graph := by
  constructor
  · exact fun _ _ h => unique_line (congrArg Subtype.val h)
  · intro W
    obtain ⟨a, ha, _⟩ := classify W.val W.property
    exact ⟨a, Subtype.ext ha.symm⟩

def move (n : ℤ) (W : Complements) : Complements := by
  refine ⟨W.val.map (T n), ?_⟩
  obtain ⟨a, ha, _⟩ := classify W.val W.property
  rw [ha, line_map]
  exact line_complement _

theorem move_graph (n : ℤ) (a : ℂ) : move n (graph a) = graph (a + n) :=
  Subtype.ext (line_map n a)

theorem move_identity (W : Complements) : move 0 W = W := by
  obtain ⟨a, rfl⟩ := parametrization.2 W
  rw [move_graph, Int.cast_zero, add_zero]

theorem move_product (n m : ℤ) (W : Complements) : move (n + m) W = move n (move m W) := by
  obtain ⟨a, rfl⟩ := parametrization.2 W
  rw [move_graph, move_graph, move_graph, Int.cast_add, add_assoc, add_comm (n : ℂ)]

theorem moves (W : Complements) : move 1 W ≠ W :=
  fun h => no_invariant _ W.property (congrArg Subtype.val h)

-- The graph of zero is the second coordinate axis.
def chosen : Complements := graph 0

theorem chosen_not_fixed : move 1 chosen ≠ chosen := moves chosen

section Action
open Actions

def complements : Action integers where
  Carrier := Complements
  act := move
  identity := move_identity
  product := move_product

abbrev E := category integers
abbrev M : Model E := ⟨fun _ => complements⟩

theorem action_cover : Epi (E.bang complements) := point_cover _ chosen

theorem no_point : ¬ Nonempty (Map (trivial integers Unit) complements) := by
  rintro ⟨s⟩
  exact moves (s.run ()) (s.natural 1 ()).symm

theorem action_local :
    Holds (E := E) (X := M.context []) (M.denote inhabitedFormula) ∧
    ¬ Nonempty (E.Hom E.one complements) :=
  ⟨inhabited complements chosen, no_point⟩

end Action

section Presheaf
open Presheaf

abbrev G := Multiplicative ℤ
abbrev Site := groupSite G
abbrev Psh := category Site

def family : Presheaf Site where
  obj _ := Complements
  res g := move g.toAdd
  identity _ := move_identity
  compose g h := move_product g.toAdd h.toAdd

abbrev FM : Model Psh := ⟨fun _ => family⟩

theorem presheaf_cover : Epi (Psh.bang family) := by
  intro U f g h
  apply Map.ext
  intro i x
  cases x
  exact congrArg (fun t : Map family U => t.app (i := i) chosen) h

theorem presheaf_no_point : ¬ Nonempty (Psh.Hom Psh.one family) := by
  rintro ⟨s⟩
  exact moves (s.app (i := ()) PUnit.unit)
    (s.natural (i := ()) (j := ()) (Multiplicative.ofAdd (1 : ℤ)) PUnit.unit).symm

theorem presheaf_local :
    Holds (E := Psh) (X := FM.context []) (FM.denote Actions.inhabitedFormula) ∧
    ¬ Nonempty (Psh.Hom Psh.one family) := by
  refine ⟨?_, presheaf_no_point⟩
  apply (hold_exists _).mpr
  exact ⟨family, _, presheaf_cover, Psh.ident family, comp_true _⟩

end Presheaf

#print axioms parametrization
#print axioms action_local
#print axioms presheaf_local
end
end ToposProof.Representations.Shear
