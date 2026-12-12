import GR.WavePairing

/-! Curvature support in a null frame and the vanishing of complete contractions. -/
namespace GR.Wave
variable {A : Type*} [CommRing A] (d : Fin 4 → A → A) (H half : A)

/-- R_{abij}, with the first index lowered by the Brinkmann metric. -/
def lower (z : Fin 4 → Fin 4) : A :=
  ∑ a, g H (z 0) a * curvature d (christoffel d (g H) (h H) half) a (z 1) (z 2) (z 3)

theorem v_gamma (D : Partial d) (v : d 1 H = 0) (e : half + half = 1)
    (a i j : Fin 4) : d 1 (gamma d H half a i j) = 0 := by
  have dv (k : Fin 4) : d 1 (d k H) = 0 := by rw [D.comm, v, D.zero]
  unfold gamma
  split_ifs <;> simp [D.mul, D.neg, D.half e, D.zero, dv]

theorem v_left (v : d 1 H = 0) (a j : Fin 4) : gamma d H half a 1 j = 0 := by
  simp [gamma, v]

theorem v_right (v : d 1 H = 0) (a i : Fin 4) : gamma d H half a i 1 = 0 := by
  simp [gamma, v]

theorem u_up (i j : Fin 4) : gamma d H half 0 i j = 0 := by
  simp [gamma]

theorem no_u {i j : Fin 4} (i0 : i ≠ 0) (j0 : j ≠ 0) (a : Fin 4) :
    gamma d H half a i j = 0 := by simp [gamma, i0, j0]

theorem lower_support (D : Partial d) (v : d 1 H = 0) (e : half + half = 1)
    (z : Fin 4 → Fin 4) (nz : lower d H half z ≠ 0) :
    (∀ k, z k ≠ 1) ∧ ∃ k, z k = 0 := by
  unfold lower at nz
  rw [connection d H half D v] at nz
  constructor
  · intro k eq
    apply nz
    fin_cases k <;> erw [eq]
    · simp [Fin.sum_univ_four, g, curvature, u_up, D.zero]
    · simp [curvature, v_right d H half v, D.zero]
    · simp [curvature, v_left d H half v, v_gamma d H half D v e, D.zero]
    · simp [curvature, v_left d H half v, v_gamma d H half D v e, D.zero]
  · by_contra hu
    have no (i : Fin 4) : z i ≠ 0 := fun h => hu ⟨i, h⟩
    apply nz
    simp [curvature, no_u d H half (no 2) (no 1), no_u d H half (no 3) (no 1), D.zero]

theorem lower_parallel_v (D : Partial d) (v : d 1 H = 0) (e : half + half = 1)
    (z : Fin 4 → Fin 4) : d 1 (lower d H half z) = 0 := by
  have vg (i j : Fin 4) : d 1 (g H i j) = 0 := by
    unfold g
    split_ifs <;> simp [v, D.one, D.zero]
  have vd (a i j k : Fin 4) : d 1 (d i (gamma d H half a j k)) = 0 := by
    rw [D.comm, v_gamma d H half D v e, D.zero]
  unfold lower
  rw [connection d H half D v]
  simp [curvature, D.sum, D.mul, D.add, D.sub, vg, vd, v_gamma d H half D v e]

theorem vanishing (D : Partial d) (v : d 1 H = 0) (e : half + half = 1)
    {n : ℕ} (hn : 0 < n) (σ : (Fin (2*n) × Bool) ≃ (Fin n × Fin 4)) :
    complete H (lower d H half) σ = 0 :=
  complete_zero H _ (lower_support d H half D v e) hn σ

end GR.Wave
