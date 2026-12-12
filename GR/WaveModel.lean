import GR.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Defs

/-! A classical nontrivial differential-ring model with four formal coordinates.
This is a model of the coordinate calculus, with no internal Kock–Lawvere axiom.
-/

namespace GR.Wave.PolynomialModel

open MvPolynomial

abbrev A := MvPolynomial (Fin 4) ℚ

noncomputable def d (i : Fin 4) (f : A) : A := pderiv i f

noncomputable def half : A := C (1 / 2 : ℚ)

noncomputable def x : A := X 2

noncomputable def y : A := X 3

theorem half_sum : half + half = 1 := by
  rw [half, ← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]

theorem dx (i : Fin 4) : d i x = if i = 2 then 1 else 0 := by
  simp only [d, x, pderiv_X, Pi.single_apply, eq_comm]

theorem dy (i : Fin 4) : d i y = if i = 3 then 1 else 0 := by
  simp only [d, y, pderiv_X, Pi.single_apply, eq_comm]

theorem deriv : GR.Partial d where
  add i f g := map_add (pderiv i) f g
  mul _ _ _ := pderiv_mul
  comm i j f := pderiv_comm i j f

theorem one_ne_zero_in_A : (1 : A) ≠ 0 := one_ne_zero

end GR.Wave.PolynomialModel
