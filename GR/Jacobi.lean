import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-! The covariant exterior derivative of the curvature vanishes.
This part needs neither a metric nor a torsion condition. -/

namespace GR.Frame

variable {I B : Type*} [NonUnitalRing B]

/-- Curvature of a matrix-valued one-form, here in any associative ring. -/
def F (D : I → B → B) (ω : I → B) (i j : I) : B :=
  D i (ω j) - D j (ω i) + (ω i * ω j - ω j * ω i)

/-- Connection in the adjoint representation. -/
def adj (D : I → B → B) (ω : I → B) (i : I) (X : B) : B :=
  D i X + (ω i * X - X * ω i)

set_option maxHeartbeats 800000 in
theorem cyclic (D : I → B → B) (ω : I → B)
    (hadd : ∀ i x y, D i (x+y) = D i x + D i y)
    (hsub : ∀ i x y, D i (x-y) = D i x - D i y)
    (hmul : ∀ i x y, D i (x*y) = D i x * y + x * D i y)
    (hcomm : ∀ i j x, D i (D j x) = D j (D i x))
    (k i j : I) :
    adj D ω k (F D ω i j) + adj D ω i (F D ω j k) + adj D ω j (F D ω k i) = 0 := by
  simp only [adj, F, hadd, hsub, hmul, hcomm k i, hcomm k j, hcomm i j,
    add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
  abel

end GR.Frame
