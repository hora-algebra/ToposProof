import GR.Koszul
import GR.Derivative

/-! Metric compatibility on covectors by differentiation of the inverse identity. -/

namespace GR

variable {A : Type*} {I : Type*} [CommRing A] [Fintype I] [DecidableEq I]
variable {g h : I → I → A} {d : I → A → A} {Γ : I → I → I → A}

private theorem metric_contraction (m : Metric g h) (co : Compatible d g Γ) (k i j : I) :
    ∑ p, d k (g i p) * h p j =
    ∑ p, g i p * (∑ a, (Γ p k a * h a j + Γ j k a * h p a)) := by
  have left : ∑ p, ∑ a, Γ a k i * g a p * h p j = Γ j k i := by
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, m.inv]
    simp
  have right : ∑ p, ∑ a, g i p * (Γ j k a * h p a) = Γ j k i := by
    rw [Finset.sum_comm]
    simp only [mul_left_comm (g i _) (Γ j k _), ← Finset.mul_sum, m.inv]
    simp
  have middle : ∑ p, ∑ a, Γ a k p * g i a * h p j =
      ∑ p, ∑ a, g i p * (Γ p k a * h a j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro p _
    ring
  simp only [co k i, Finset.sum_mul, add_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [left, middle, right, add_comm]

theorem inverse_compatible (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (k i j : I) : d k (h i j) = - ∑ a, (Γ i k a * h a j + Γ j k a * h i a) := by
  let u (p : I) := d k (h p j) + ∑ a, (Γ p k a * h a j + Γ j k a * h p a)
  have low (l : I) : ∑ p, g l p * u p = 0 := by
    have zero : d k (∑ p, g l p * h p j) = 0 := by
      rw [m.inv l j]
      split
      · exact hd.one k
      · exact hd.zero k
    rw [hd.sum k] at zero
    simp only [hd.mul, Finset.sum_add_distrib] at zero
    rw [metric_contraction m co] at zero
    unfold u
    simp only [mul_add, Finset.sum_add_distrib] at zero ⊢
    rw [add_comm]
    exact zero
  apply eq_neg_of_add_eq_zero_left
  change u i = 0
  rw [← raise_lower m u i]
  simp only [low, mul_zero, Finset.sum_const_zero]

end GR
