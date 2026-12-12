import GR.WaveScalars
import GR.WaveJetPairing

/-! Support of iterated covariant derivatives of a Brinkmann wave. -/
namespace GR.Wave

variable {A : Type*} [CommRing A] (d : Fin 4 → A → A) (H half : A) {m : ℕ}

/-- Covariant differentiation of an m-covariant tensor, with the new
derivative slot first. -/
def next (T : (Fin m → Fin 4) → A) (z : Fin (m+1) → Fin 4) : A :=
  d (z 0) (T (Fin.tail z)) -
    ∑ i : Fin m, ∑ a, gamma d H half a (z 0) (z i.succ) *
      T (Function.update (Fin.tail z) i a)

theorem next_supported (D : Partial d) (v : d 1 H = 0) (e : half + half = 1)
    (T : (Fin m → Fin 4) → A) (supp : Supported T) (tv : ∀ z, d 1 (T z) = 0) :
    Supported (next d H half T) ∧ ∀ z, d 1 (next d H half T z) = 0 := by
  constructor
  · intro z hn
    constructor
    · intro k h
      apply hn
      cases k using Fin.cases with
      | zero => simp [next, h, tv, v_left d H half v]
      | succ k =>
        have ht : T (Fin.tail z) = 0 := by
          by_contra hn'
          exact (supp _ hn').1 k h
        rw [next, ht, D.zero, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
        by_cases hi : k = i
        · subst i
          rw [h, v_right d H half v, zero_mul]
        · apply mul_eq_zero_of_right
          by_contra hn'
          apply (supp _ hn').1 k
          rw [Function.update_of_ne hi]
          exact h
    · by_contra hn'
      have hu : ∀ i, z i ≠ 0 := fun i hi => hn' ⟨i, hi⟩
      have ht : T (Fin.tail z) = 0 := by
        by_contra ht'
        obtain ⟨i, hi⟩ := (supp _ ht').2
        exact hu i.succ hi
      apply hn
      rw [next, ht, D.zero, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
      rw [no_u d H half (hu 0) (hu i.succ) a, zero_mul]
  · intro z
    rw [next, D.sub, D.comm, tv, D.zero, D.sum, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [D.sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [D.mul, v_gamma d H half D v e, tv, zero_mul, mul_zero, add_zero]

end GR.Wave
