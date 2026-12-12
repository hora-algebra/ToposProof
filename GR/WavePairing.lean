import GR.Wave
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Complete metric contractions in null coordinates

A pairing assigns the two ends of each inverse metric to the slots of the
covariant tensors. A bijection ensures every slot occurs exactly once.
-/

namespace GR.Wave

variable {A : Type*} [CommRing A] {n : ℕ}

/-- Complete contraction of n four-covariant tensors of the same kind. -/
def complete (H : A) (T : (Fin 4 → Fin 4) → A)
    (σ : (Fin (2*n) × Bool) ≃ (Fin n × Fin 4)) : A :=
  ∑ x : (Fin n × Fin 4 → Fin 4),
    (∏ i : Fin n, T (fun k => x (i,k))) *
    (∏ p : Fin (2*n), h H (x (σ (p,false))) (x (σ (p,true))))

private theorem left_null (H : A) (i : Fin 4) (hi : i ≠ 1) : h H 0 i = 0 := by
  fin_cases i <;> simp_all [h]

private theorem right_null (H : A) (i : Fin 4) (hi : i ≠ 1) : h H i 0 = 0 := by
  rw [(metric H).invSymm]
  exact left_null H i hi

/-- If each supported component has a u slot and no v slot, every complete
metric contraction with a positive number of factors vanishes termwise.
No integral-domain hypothesis is needed. -/
theorem complete_zero (H : A) (T : (Fin 4 → Fin 4) → A)
    (supp : ∀ z, T z ≠ 0 → (∀ i, z i ≠ 1) ∧ ∃ i, z i = 0)
    (hn : 0 < n) (σ : (Fin (2*n) × Bool) ≃ (Fin n × Fin 4)) :
    complete H T σ = 0 := by
  unfold complete
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hT : (∏ i : Fin n, T (fun k => x (i,k))) = 0
  · rw [hT, zero_mul]
  have active (i : Fin n) : T (fun k => x (i,k)) ≠ 0 := by
    intro hzero
    exact hT (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
  have noV (a : Fin n × Fin 4) : x a ≠ 1 := (supp _ (active a.1)).1 a.2
  obtain ⟨k, hk⟩ := (supp _ (active ⟨0, hn⟩)).2
  obtain ⟨⟨p,b⟩, hp⟩ := σ.surjective (⟨0, hn⟩, k)
  have hu : x (σ (p,b)) = 0 := (congrArg x hp).trans hk
  apply mul_eq_zero_of_right
  refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
  cases b
  · rw [hu]
    exact left_null H _ (noV _)
  · rw [hu]
    exact right_null H _ (noV _)

end GR.Wave
