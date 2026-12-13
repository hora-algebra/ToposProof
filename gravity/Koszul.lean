import gravity.Scalar
import gravity.KoszulSyntax

/-! Coefficients of metric jets and paired finite sums in the smooth model.
The Koszul calculation works for an arbitrary object of frame labels. -/
namespace ToposProof.Gravity
open GR.Synthetic GR.Synthetic.Formal Base Model
noncomputable section

def real (a : ℝ) : Hom terminal line where
  app {A} _ := constants A (A.scalar a)
  natural φ _ := ((sample Line).natural φ _).trans (congrArg (constants _) (φ.real a))

def half : Hom terminal line := real (1 / 2)

theorem real_halves {A : Stage} (u : terminal.space.obj A) :
    half.app u + half.app u = 1 := by
  change constants A (A.scalar (1/2)) + constants A (A.scalar (1/2)) = 1
  rw [← map_add, ← map_add, show (1:ℝ)/2 + 1/2 = 1 by norm_num, map_one, map_one]

namespace Koszul
variable (I : Sheaf)

abbrev model : Model E := ⟨fun
  | 0 => delta
  | 1 => I
  | _ => line⟩

abbrev r := Ty.atom 2
abbrev d := Ty.atom 0

def ops : (model I).Env ctx E.one :=
  ((model I).taut []).cons (a := r) zero
  |>.cons (a := r) unit
  |>.cons (a := .arr r r) (named negate)
  |>.cons (a := .arr r (.arr r r)) (named₂ times)
  |>.cons (a := .arr d r) (named inc)
  |>.cons (a := r) half
  |>.cons (a := .arr r (.arr r r)) (named₂ plus)

abbrev Law (p : Form ctx) := Holds (eval p (ops I))

theorem two_halves_valid : Law I law_two_halves := by
  apply (hold_equal _ _).mpr
  exact Morph.ext (fun _ v => real_halves v)

theorem describe_valid : Law I law_describe := description_valid (.arr d r) r (ops I)

theorem all_valid : Satisfies (ops I) laws := by
  refine Satisfies.cons ?_ Scalar.kl_valid
  refine Satisfies.cons ?_ Scalar.add_assoc_valid
  refine Satisfies.cons ?_ Scalar.add_comm_valid
  refine Satisfies.cons ?_ Scalar.add_neg_valid
  refine Satisfies.cons ?_ Scalar.add_zero_valid
  refine Satisfies.cons ?_ Scalar.covers_valid
  refine Satisfies.cons ?_ (describe_valid I)
  refine Satisfies.cons ?_ Scalar.dist_valid
  refine Satisfies.cons ?_ Scalar.monic_valid
  refine Satisfies.cons ?_ Scalar.mul_assoc_valid
  refine Satisfies.cons ?_ Scalar.mul_comm_valid
  refine Satisfies.cons ?_ Scalar.mul_one_valid
  refine Satisfies.cons ?_ Scalar.square_valid
  refine Satisfies.cons ?_ (two_halves_valid I)
  intro _ h
  cases h

def smooth : (model I).TheoryModel laws := ⟨ops I, all_valid I⟩

#print axioms all_valid
end Koszul
end
end ToposProof.Gravity
