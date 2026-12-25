import representation.Gabriel

/-! Numerical checks of the bijection with dimension vectors. The Tits form of
a tripod is evaluated by enumeration within a proved bound on the coordinates.
The three classes for one arrow agree with the direct classification. -/
namespace ToposProof.Representations.Dynkin
open Finset
open Parallel (Classes Vertex classCount)

def form (a : Fin 3 → ℕ) (d : Arms a → ℕ) : ℤ :=
  ∑ v, (d v : ℤ) * d v - ∑ w : (Σ i, Fin (a i)), (d (some w) : ℤ) * d (Arms.parent w)

theorem tits_form (a) (d : Arms a → ℕ) : Tits.tits (edges (Arms a)) (Tits.cast d) = form a d := by
  have : Fintype (Arrows (Arms a)) := Fintype.ofEquiv _ (Arms.arrows a)
  rw [tits_arrows, ← (Arms.arrows a).sum_comp]; rfl

theorem count (a) (b : ℕ)
    (h : ∀ d : Arms a → ℕ, Tits.tits (edges (Arms a)) (Tits.cast d) = 1 → ∀ v, d v < b) :
    Nat.card (Roots (Arms a)) = Fintype.card {d : Arms a → Fin b // form a (fun v => d v) = 1} := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ⟨fun d => ⟨fun v => ⟨d.1 v, h d.1 d.2 v⟩, by
    rw [← tits_form]; exact d.2⟩, fun d => ⟨fun v => d.1 v, by rw [tits_form]; exact d.2⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem bound_two (c x : ℤ) (hc : 0 ≤ c) (hx : 0 ≤ x) (e : c^2 + (x*x - x*c) = 1) : c < 3 ∧ x < 3 := by
  constructor <;> nlinarith [sq_nonneg (2*x-c), sq_nonneg (2*c-x)]
private theorem bound_four (c x y z : ℤ) (hc : 0 ≤ c)
    (e : c^2 + (x*x - x*c + (y*y - y*c) + (z*z - z*c)) = 1) : c < 3 ∧ x < 3 ∧ y < 3 ∧ z < 3 := by
  have hc3 : c < 3 := by nlinarith [sq_nonneg (2*x-c), sq_nonneg (2*y-c), sq_nonneg (2*z-c)]
  refine ⟨hc3, ?_, ?_, ?_⟩ <;>
    (interval_cases c <;> nlinarith [sq_nonneg (2*x-1), sq_nonneg (2*y-1), sq_nonneg (2*z-1),
      sq_nonneg (x-1), sq_nonneg (y-1), sq_nonneg (z-1), sq_nonneg x, sq_nonneg y, sq_nonneg z])
private theorem bound_three (c x y : ℤ) (hx : 0 ≤ x)
    (e : c^2 + (x*x + y*y - (x*c + y*x)) = 1) : c < 3 ∧ x < 3 ∧ y < 3 := by
  have hx3 : x < 3 := by nlinarith [sq_nonneg (2*c-x), sq_nonneg (2*y-x)]
  refine ⟨?_, hx3, ?_⟩ <;>
    (interval_cases x <;> nlinarith [sq_nonneg (2*c-1), sq_nonneg (2*y-1), sq_nonneg (c-1),
      sq_nonneg (y-1), sq_nonneg c, sq_nonneg y])

theorem roots_A2 : Nat.card (Roots (A 2)) = 3 := by
  refine (count _ 3 fun d h v => ?_).trans (by decide +kernel)
  rw [Arms.tits_arms, Fin.sum_univ_three] at h
  simp [Arms.arm, Arms.before, Arms.along, Tits.cast] at h
  have := bound_two _ _ (by positivity) (by positivity) h
  rcases v with _ | ⟨i, k, hk⟩
  · exact_mod_cast this.1
  · fin_cases i <;> simp at hk
    subst hk
    exact Int.ofNat_lt.1 this.2

theorem roots_D4 : Nat.card (Roots (D 4)) = 12 := by
  refine (count _ 3 fun d h v => ?_).trans (by decide +kernel)
  rw [Arms.tits_arms, Fin.sum_univ_three] at h
  simp [Arms.arm, Arms.before, Arms.along, Tits.cast] at h
  have := bound_four _ _ _ _ (by positivity) h
  rcases v with _ | ⟨i, k, hk⟩
  · exact_mod_cast this.1
  · fin_cases i <;> simp at hk <;> subst hk
    · exact Int.ofNat_lt.1 this.2.1
    · exact Int.ofNat_lt.1 this.2.2.1
    · exact Int.ofNat_lt.1 this.2.2.2

theorem roots_A3 : Nat.card (Roots (A 3)) = 6 := by
  refine (count _ 3 fun d h v => ?_).trans (by decide +kernel)
  rw [Arms.tits_arms, Fin.sum_univ_three] at h
  simp [Arms.arm, Finset.sum_range_succ, Arms.before, Arms.along, Tits.cast] at h
  have := bound_three _ _ _ (by positivity) h
  rcases v with _ | ⟨i, k, hk⟩
  · exact_mod_cast this.1
  · fin_cases i <;> simp at hk
    interval_cases k
    · exact Int.ofNat_lt.1 this.2.1
    · exact Int.ofNat_lt.1 this.2.2

/-- The number of classes over any field, from the count of dimension vectors. -/
theorem small_counts (K : Type) [Field K] :
    Nat.card (Classes K (A 2)) = 3 ∧ Nat.card (Classes K (A 3)) = 6 ∧
    Nat.card (Classes K (D 4)) = 12 ∧ Nat.card (Classes K (Vertex Unit)) = 3 := by
  have f (Q : Type) [Quiver.{0} Q] [Finite Q] [Nonempty Q]
      (c : ∀ i j : Q, Relation.EqvGen (fun i j => Nonempty (i ⟶ j)) i j) (h : IsDynkin Q) :
      Finite (Classes K Q) := (finite_iff_dynkin K c).2 h
  have : Nonempty (A 2) := ⟨none⟩
  have : Nonempty (A 3) := ⟨none⟩
  have : Nonempty (D 4) := ⟨none⟩
  refine ⟨(card_roots (f _ connected (.inl ⟨2, by decide, ⟨.refl _⟩⟩))).trans roots_A2,
    (card_roots (f _ connected (.inl ⟨3, by decide, ⟨.refl _⟩⟩))).trans roots_A3,
    (card_roots (f _ connected (.inr (.inl ⟨4, by decide, ⟨.refl _⟩⟩)))).trans roots_D4,
    (Nat.card_congr (classCount K)).trans (Nat.card_fin 3)⟩

#print axioms small_counts
end ToposProof.Representations.Dynkin
