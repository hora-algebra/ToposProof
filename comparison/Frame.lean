import comparison.JetSyntax
import comparison.MetricEquiv

/-! Discharge the finite frame premises at arbitrary parameters, with the
specific sum and basis that the component comparison evaluates. -/
namespace ToposProof.Gravity.Jet
open GR.Synthetic GR.Synthetic.Formal Base Model Four Koszul Coordinates
noncomputable section

variable {X : Sheaf}

abbrev standard (X : Sheaf) :=
  System.valid (sumOp X) (axes X)

theorem sum_four (v : Hom X V) (x : X.space.obj A) :
    (call (sumOp X) v).app x = ((read v 0).app x + (read v 1).app x) +
                                  ((read v 2).app x + (read v 3).app x) := by
  rw [← four_eq_sum]
  exact plusFour_apply _ _

theorem standard_from (law : Law I CoordinateSystem.goal) (X : Sheaf) : standard X := by
  apply CoordinateSystem.applyTo (fixed X 0) (fixed X 1) (fixed X 2) (fixed X 3) _ _ law
  · unfold Axes.valid Axes.term
    rw [and_eval]
    constructor
    · apply all_at.mpr
      intro U s t
      exact exhaustive t
    · simp only [and_eval, eq_eval]
      exact ⟨Morph.ext (fun _ x => axis_entry 0 0 x),
        Morph.ext (fun _ x => axis_entry 0 1 x),
        Morph.ext (fun _ x => axis_entry 0 2 x),
        Morph.ext (fun _ x => axis_entry 0 3 x),
        Morph.ext (fun _ x => axis_entry 1 0 x),
        Morph.ext (fun _ x => axis_entry 1 1 x),
        Morph.ext (fun _ x => axis_entry 1 2 x),
        Morph.ext (fun _ x => axis_entry 1 3 x),
        Morph.ext (fun _ x => axis_entry 2 0 x),
        Morph.ext (fun _ x => axis_entry 2 1 x),
        Morph.ext (fun _ x => axis_entry 2 2 x),
        Morph.ext (fun _ x => axis_entry 2 3 x),
        Morph.ext (fun _ x => axis_entry 3 0 x),
        Morph.ext (fun _ x => axis_entry 3 1 x),
        Morph.ext (fun _ x => axis_entry 3 2 x),
        Morph.ext (fun _ x => axis_entry 3 3 x)⟩
  · unfold Sum.valid Sum.term
    apply all_at.mpr
    intro U s v
    apply eq_eval.mpr
    apply Morph.ext
    intro A x
    exact sum_four v x

theorem standard_frame (laws : Certified) (X : Sheaf) : standard X :=
  standard_from laws.coordinate_system X

#print axioms standard_from
#print axioms standard_frame
end
end ToposProof.Gravity.Jet
