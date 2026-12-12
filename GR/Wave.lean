import GR.Derivative
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Four-dimensional Brinkmann waves

Indices 0,1,2,3 stand for u,v,x,y. The line element is
H du² + 2 du dv + dx² + dy², with ∂ᵥ H = 0.
-/

namespace GR.Wave

variable {A : Type*} [CommRing A]

/-- Metric in null coordinates. -/
def g (H : A) (i j : Fin 4) : A :=
  if i = 0 ∧ j = 0 then H
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = j ∧ 2 ≤ i) then 1 else 0

/-- Its inverse has a single profile-dependent component. -/
def h (H : A) (i j : Fin 4) : A :=
  if i = 1 ∧ j = 1 then -H
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = j ∧ 2 ≤ i) then 1 else 0

set_option maxHeartbeats 1000000 in
theorem metric (H : A) : Metric (g H) (h H) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [g, h, Fin.sum_univ_four]

variable (d : Fin 4 → A → A) (H half : A)

/-- The nonzero coefficients of the connection in Brinkmann coordinates. -/
def gamma (a i j : Fin 4) : A :=
  if a = 1 ∧ i = 0 then half * d j H
  else if a = 1 ∧ j = 0 then half * d i H
  else if 2 ≤ a ∧ i = 0 ∧ j = 0 then -(half * d a H)
  else 0

set_option maxHeartbeats 1800000 in
theorem connection (D : Partial d) (v : d 1 H = 0) :
    christoffel d (g H) (h H) half = gamma d H half := by
  funext a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [christoffel, g, h, gamma, Fin.sum_univ_four, D.zero, D.one, v]

private theorem dv (D : Partial d) (v : d 1 H = 0) (i : Fin 4) : d 1 (d i H) = 0 := by
  rw [D.comm, v, D.zero]

/-- Transverse Laplacian of the profile. -/
def lap : A := d 2 (d 2 H) + d 3 (d 3 H)

set_option maxHeartbeats 3000000 in
theorem ricci_formula (D : Partial d) (v : d 1 H = 0) (e : half + half = 1)
    (i j : Fin 4) :
    ricci (curvature d (christoffel d (g H) (h H) half)) i j =
      if i = 0 ∧ j = 0 then -(half * lap d H) else 0 := by
  rw [connection d H half D v]
  fin_cases i <;> fin_cases j <;>
    simp [ricci, curvature, gamma, lap, Fin.sum_univ_four, D.neg,
      D.zero, D.mul, D.half e, dv d H D v, v]
  ring

theorem tidal (D : Partial d) (v : d 1 H = 0) (e : half + half = 1) :
    curvature d (christoffel d (g H) (h H) half) 2 0 2 0 =
      -(half * d 2 (d 2 H)) := by
  rw [connection d H half D v]
  simp [curvature, gamma, D.neg, D.zero, D.mul, D.half e]

/-- For this ansatz the vacuum field equations are exactly transverse harmonicity. -/
theorem vacuum_iff (D : Partial d) (v : d 1 H = 0) (e : half + half = 1)
    (κ : A) :
    Field (g H) (h H) (ricci (curvature d (christoffel d (g H) (h H) half)))
      (fun _ _ => 0) half 0 κ ↔ lap d H = 0 := by
  have scal : trace (h H) (ricci (curvature d (christoffel d (g H) (h H) half))) = 0 := by
    simp [trace, Fin.sum_univ_four, ricci_formula d H half D v e, h]
  constructor
  · intro F
    have a := F 0 0
    simp [einstein, scal, ricci_formula d H half D v e] at a
    calc
      lap d H = (half + half) * lap d H := by rw [e, one_mul]
      _ = 0 := by rw [add_mul, a, zero_add]
  · intro a i j
    simp [einstein, scal, ricci_formula d H half D v e, a]


/-- In any differential ring with two transverse coordinate functions,
the profile x² − y² gives exact vacuum with a unit tidal component. -/
theorem quadratic (D : Partial d) (e : half + half = 1) (x y : A)
    (dx : ∀ i, d i x = if i = 2 then 1 else 0) (dy : ∀ i, d i y = if i = 3 then 1 else 0)
    (κ : A) :
    let P := x*x - y*y
    let R := curvature d (christoffel d (g P) (h P) half)
    Field (g P) (h P) (ricci R) (fun _ _ => 0) half 0 κ ∧ R 2 0 2 0 = -1 := by
  have v : d 1 (x*x - y*y) = 0 := by simp [D.sub, D.mul, dx, dy]
  have xx : d 2 (d 2 (x*x - y*y)) = 1 + 1 := by
    simp [D.sub, D.mul, D.add, dx, dy]
  have yy : d 3 (d 3 (x*x - y*y)) = -(1 + 1) := by
    simp [D.sub, D.mul, D.add, dx, dy, D.neg]
  constructor
  · rw [vacuum_iff d _ half D v e κ, lap, xx, yy, add_neg_cancel]
  · rw [tidal d _ half D v e, xx, mul_add, mul_one, e]

end GR.Wave
