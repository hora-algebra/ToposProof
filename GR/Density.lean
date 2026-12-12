import GR.Tensor
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Varying an invertible volume density over a commutative ring. -/
namespace GR
open TrivSqZeroExt
open scoped DualNumber

variable {A I : Type*} [CommRing A] [Fintype I] [DecidableEq I]

/-- Differentiate the inverse matrix in the product G H = 1.
The coefficient of the square-zero parameter is the matrix trace. -/
private theorem det_inverse_derivative (G H : Matrix I I A) (gh : G * H = 1)
    (D : A → A) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = D x * y + x * D y) :
    D G.det = -G.det * (G * H.map D).trace := by
  have zero : D 0 = 0 := by
    have hz := add 0 0
    rw [zero_add] at hz
    exact add_left_cancel (hz.symm.trans (add_zero _).symm)
  have one : D 1 = 0 := by
    have ho := mul 1 1
    simp only [one_mul, mul_one] at ho
    exact add_left_cancel (ho.symm.trans (add_zero _).symm)
  let E : A →+* A[ε] := {
    toFun := fun x => (x, D x)
    map_zero' := TrivSqZeroExt.ext rfl zero
    map_one' := TrivSqZeroExt.ext rfl one
    map_add' := fun x y => TrivSqZeroExt.ext rfl (add x y)
    map_mul' := fun x y => TrivSqZeroExt.ext rfl (by
      change D (x*y) = x * D y + D x * y
      rw [mul, add_comm]) }
  let C : A →+* A[ε] := inlHom A A
  let T := G * H.map D
  have expand : E.mapMatrix H = C.mapMatrix H + (ε : A[ε]) • C.mapMatrix (H.map D) := by
    apply Matrix.ext
    intro i j
    refine TrivSqZeroExt.ext ?_ ?_
    · change H i j = H i j + 0 * D (H i j)
      ring
    · change D (H i j) = 0 + (0 * 0 + 1 * D (H i j))
      ring
  have fact : C.mapMatrix G * E.mapMatrix H = 1 + (ε : A[ε]) • C.mapMatrix T := by
    rw [expand, mul_add, ← map_mul, gh, map_one]
    congr 1
    unfold T
    rw [map_mul]
    exact Matrix.mul_smul (C.mapMatrix G) (ε : A[ε]) (C.mapMatrix (H.map D))
  have tr : (C.mapMatrix T).trace = C T.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum]
  have extracted := congrArg Matrix.det fact
  rw [Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det,
    Matrix.det_one_add_smul, DualNumber.eps_pow_two, mul_zero, add_zero, tr] at extracted
  have coeff := congrArg TrivSqZeroExt.snd extracted
  change G.det * D H.det + 0 * H.det = 0 + (T.trace * 1 + 0 * 0) at coeff
  simp only [zero_mul, zero_add, add_zero, mul_one] at coeff
  have det_inv : G.det * H.det = 1 := by rw [← Matrix.det_mul, gh, Matrix.det_one]
  calc
    D G.det = D G.det * (G.det * H.det) := by rw [det_inv, mul_one]
    _ = G.det * D (G.det * H.det) - G.det * (G.det * D H.det) := by rw [mul]; ring
    _ = -G.det * T.trace := by rw [det_inv, one, coeff]; ring

variable {g h : I → I → A}

private theorem Metric.matrix_right_inverse (m : Metric g h) :
    Matrix.of g * Matrix.of h = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact m.inv i j

theorem density_unit {ρ : A} (m : Metric g h) (det : ρ^2 = -(Matrix.of g).det) :
    IsUnit ρ := by
  apply (isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide)).mp
  rw [det]
  apply IsUnit.neg
  apply isUnit_of_mul_isUnit_left (y := (Matrix.of h).det)
  rw [← Matrix.det_mul, m.matrix_right_inverse, Matrix.det_one]
  exact isUnit_one

/-- If the local unit density squares to minus the metric determinant, its
logarithmic derivative is minus half the metric trace of the inverse variation. -/
theorem density_variation (m : Metric g h) (D : A → A)
    (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = D x * y + x * D y)
    (half ρ : A) (two : half + half = 1) (unit : IsUnit ρ)
    (det : ρ^2 = -(Matrix.of g).det) :
    D ρ = -half * ρ * trace (fun i j => D (h i j)) g := by
  have gh := m.matrix_right_inverse
  have tr : (Matrix.of g * (Matrix.of h).map D).trace = trace (fun i j => D (h i j)) g := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      trace]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [m.invSymm j i, mul_comm]
  have zero : D 0 = 0 := by
    have hz := add 0 0
    rw [zero_add] at hz
    exact add_left_cancel (hz.symm.trans (add_zero _).symm)
  have dif := add (ρ * ρ) (Matrix.of g).det
  rw [← pow_two, det, neg_add_cancel, zero] at dif
  rw [← det, pow_two, mul, det_inverse_derivative _ _ gh D add mul, tr,
    show (Matrix.of g).det = -(ρ^2) by rw [det, neg_neg]] at dif
  apply unit.mul_left_cancel
  calc
    _ = (half + half) * (ρ * D ρ) := by rw [two, one_mul]
    _ = ρ * (-half * ρ * trace (fun i j => D (h i j)) g) +
        half * (D ρ * ρ + ρ * D ρ + -(-(ρ^2)) * trace (fun i j => D (h i j)) g) := by ring
    _ = _ := by rw [← dif, mul_zero, add_zero]

/-- Compatibility identifies the logarithmic coordinate derivative of the
density with the trace of the corresponding connection matrix. -/
theorem density_partial {d : I → A → A} {Γ : I → I → I → A}
    (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (half ρ : A) (two : half + half = 1) (unit : IsUnit ρ)
    (det : ρ^2 = -(Matrix.of g).det) (k : I) :
    d k ρ = ρ * ∑ a, Γ a k a := by
  have first : (∑ i, ∑ j, ∑ a, Γ i k a * h a j * g i j) = ∑ a, Γ a k a := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    calc
      _ = ∑ a, Γ i k a * ∑ j, g i j * h j a := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
        rw [m.invSymm a j]
        ring
      _ = _ := by simp [m.inv]
  have second : (∑ i, ∑ j, ∑ a, Γ j k a * h i a * g i j) = ∑ a, Γ a k a := by
    rw [← first, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [m.invSymm i a, m.symm i j]
  rw [density_variation m (d k) (hd.add k) (hd.mul k) half ρ two unit det]
  simp only [trace, inverse_compatible m hd co, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul,
    add_mul, Finset.sum_add_distrib, first, second]
  calc
    _ = (half + half) * ρ * (∑ a, Γ a k a) := by ring
    _ = _ := by rw [two, one_mul]

/-- Every first-order perturbation of the metric admits a first-order
density extending the chosen branch of the square root. -/
theorem density_lift {g' : I → I → A[ε]} (m : Metric g h)
    (half ρ : A) (two : half + half = 1) (det : ρ^2 = -(Matrix.of g).det)
    (e : ∀ i j, (g' i j).fst = g i j) :
    ∃ z : A[ε], z.fst = ρ ∧ z^2 = -(Matrix.of g').det := by
  let f : A[ε] →+* A := (fstHom A A A).toRingHom
  have red : f.mapMatrix (Matrix.of g') = Matrix.of g := Matrix.ext e
  have base : (Matrix.of g').det.fst = (Matrix.of g).det := by
    change f (Matrix.of g').det = _
    rw [RingHom.map_det, red]
  let t := (Matrix.of g').det.snd
  let v : A := (↑(density_unit m det).unit⁻¹ : A) * (-half * t)
  have hv : ρ * v = -half * t := by
    unfold v
    rw [← mul_assoc, (density_unit m det).mul_val_inv, one_mul]
  let z : A[ε] := (ρ, v)
  refine ⟨z, rfl, ?_⟩
  rw [pow_two]
  refine TrivSqZeroExt.ext ?_ ?_
  · change ρ * ρ = -(Matrix.of g').det.fst
    rw [← pow_two, det, base]
  · change ρ * v + v * ρ = -t
    rw [mul_comm v ρ, hv]
    calc
      _ = -(half + half) * t := by ring
      _ = _ := by rw [two, neg_one_mul]

end GR
