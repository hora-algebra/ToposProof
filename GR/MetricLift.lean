import GR.Tensor
import Mathlib.Algebra.DualNumber

/-! Every symmetric variation of the inverse metric lifts over the dual numbers.
The derivative of the metric itself is the negative sandwich product. -/

namespace GR
open TrivSqZeroExt
open scoped DualNumber

variable {A I : Type*} [CommRing A] [Fintype I] [DecidableEq I] {g h : I → I → A}

theorem metric_lift (m : Metric g h) (K : I → I → A) (sym : ∀ i j, K i j = K j i) :
    ∃ G : I → I → A[ε], (∀ i j, (G i j).fst = g i j) ∧
      Metric G (fun i j => ((h i j, K i j) : A[ε])) := by
  let B (i j : I) := ∑ a, g i a * K a j
  let F (i j : I) := ∑ b, B i b * g b j
  have symmetric (i j : I) : F i j = F j i := by
    simp only [F, B, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [m.symm i a, m.symm b j, sym a b]
    ring
  have cancel (i j : I) : (∑ k, F i k * h k j) = B i j := by
    simp only [F, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, m.inv]
  refine ⟨fun i j => (g i j, -F i j), fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i j
    exact TrivSqZeroExt.ext (m.symm i j) (congrArg Neg.neg (symmetric i j))
  · intro i j
    exact TrivSqZeroExt.ext (m.invSymm i j) (sym i j)
  · intro i j
    apply TrivSqZeroExt.ext
    · rw [fst_sum]
      change (∑ k, g i k * h k j) = _
      rw [m.inv]
      split <;> rfl
    · rw [snd_sum]
      change (∑ k, (g i k * K k j + -F i k * h k j)) = _
      simp only [neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, cancel]
      change B i j + -B i j = _
      rw [add_neg_cancel]
      split <;> rfl

end GR
