import GR.WavePairing
import Mathlib.Data.Fintype.Sigma

/-!
# Metric contractions of mixed curvature jets

Each factor carries its own order kᵢ of covariant differentiation, so it
has 4 + kᵢ slots. The target of σ remembers which factor owns each slot.
-/

namespace GR.Wave

variable {A : Type*} [CommRing A]

/-- Each supported component has a u slot and no v slot. -/
def Supported {m : ℕ} (T : (Fin m → Fin 4) → A) : Prop :=
  ∀ z, T z ≠ 0 → (∀ i, z i ≠ 1) ∧ ∃ i, z i = 0

/-- Every slot of every jet is assigned to exactly one end of an inverse metric. -/
def completeJets {n p : ℕ} (H : A) (k : Fin n → ℕ)
    (T : (i : Fin n) → (Fin (4+k i) → Fin 4) → A)
    (σ : (Fin p × Bool) ≃ (Σ i : Fin n, Fin (4+k i))) : A :=
  ∑ x : ((Σ i : Fin n, Fin (4+k i)) → Fin 4),
    (∏ i : Fin n, T i (fun j => x ⟨i,j⟩)) *
    (∏ q : Fin p, h H (x (σ (q,false))) (x (σ (q,true))))

private theorem null_entry (H : A) (i : Fin 4) (hi : i ≠ 1) : h H 0 i = 0 := by
  fin_cases i <;> simp_all [h]

/-- Under the support condition, every complete metric contraction of a
nonempty collection of mixed-order jets vanishes. -/
theorem completeJets_zero {n p : ℕ} (H : A) (k : Fin n → ℕ)
    (T : (i : Fin n) → (Fin (4+k i) → Fin 4) → A)
    (supp : ∀ i, Supported (T i)) (hn : 0 < n)
    (σ : (Fin p × Bool) ≃ (Σ i : Fin n, Fin (4+k i))) :
    completeJets H k T σ = 0 := by
  unfold completeJets
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hT : (∏ i : Fin n, T i (fun j => x ⟨i,j⟩)) = 0
  · rw [hT, zero_mul]
  have active (i : Fin n) : T i (fun j => x ⟨i,j⟩) ≠ 0 := by
    intro hzero
    exact hT (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
  have noV (a : Σ i : Fin n, Fin (4+k i)) : x a ≠ 1 :=
    (supp a.1 _ (active a.1)).1 a.2
  obtain ⟨j, hj⟩ := (supp _ _ (active ⟨0, hn⟩)).2
  obtain ⟨⟨q,b⟩, hq⟩ := σ.surjective ⟨⟨0, hn⟩, j⟩
  have hu : x (σ (q,b)) = 0 := (congrArg x hq).trans hj
  apply mul_eq_zero_of_right
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  cases b
  · rw [hu]
    exact null_entry H _ (noV _)
  · rw [hu, (metric H).invSymm]
    exact null_entry H _ (noV _)

end GR.Wave
