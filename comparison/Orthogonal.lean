import comparison.FrameAlgebra

/-! Orthogonalize over any commutative ring while keeping the original
frame over one residue homomorphism. Elimination uses no division.
Only the final normalization will need positive smooth square roots. -/
namespace ToposProof.Gravity.Lorentz
open GR.Synthetic GR.PerfectPairing
noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B]
  {g e : Array A} {f : A →+* B}

def remove (g : Array A) (i : Four) (u v : Four → A) (k : Four) : A :=
  sign A i * (gram g u u * v k - gram g u v * u k)

theorem gram_remove (g : Array A) (i : Four) (u v w : Four → A) :
    gram g w (remove g i u v) =
      sign A i * (gram g u u * gram g w v - gram g u v * gram g w u) := by
  unfold remove gram
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem remove_fixed (h : Frame (map f g) (map f e)) {i j : Four} (lt : i < j) (k : Four) :
    f (remove g i (e i) (e j) k) = f (e j k) := by
  have diag : f (gram g (e i) (e i)) = sign B i := by
    rw [map_gram]
    exact (h i i).trans (ite_eq_left rfl)
  have off : f (gram g (e i) (e j)) = 0 := by
    rw [map_gram]
    exact (h i j).trans (ite_eq_right lt.ne)
  have sign_map : f (sign A i) = sign B i := by
    unfold sign
    split <;> simp
  rw [remove, map_mul, sign_map, map_sub, map_mul, map_mul, diag, off, zero_mul,
    sub_zero, ← mul_assoc, sign_sq, one_mul]

def Step (g e : Array A) (n : ℕ) : Prop :=
  ∀ i j : Four, i.val < n → i < j → gram g (e i) (e j) = 0

theorem orthogonal_step (h : Frame (map f g) (map f e)) (n : ℕ) (le : n ≤ 4) :
    ∃ z : Array A, Step g z n ∧ map f z = map f e := by
  induction n with
  | zero =>
    refine ⟨e, ?_, rfl⟩
    intro i j hi
    omega
  | succ n ih =>
    obtain ⟨v,prev,hv⟩ := ih (by omega)
    let p : Four := ⟨n,by omega⟩
    let z : Array A := fun j => if p < j then remove g p (v p) (v j) else v j
    refine ⟨z, ?_, ?_⟩
    · intro i j hi ij
      have ip : i ≤ p := Nat.le_of_lt_succ hi
      rw [show z i = v i from ite_eq_right (not_lt.mpr ip)]
      by_cases pj : p < j
      · rw [show z j = _ from ite_eq_left pj, gram_remove]
        rcases ip.eq_or_lt with rfl | lt
        · ring
        · have in' : i.val < n := lt
          rw [prev i j in' ij, prev i p in' lt, mul_zero, mul_zero, sub_zero, mul_zero]
      · rw [show z j = v j from ite_eq_right pj]
        exact prev i j (lt_of_lt_of_le ij (not_lt.mp pj)) ij
    · refine Eq.trans ?_ hv
      funext i k
      change f (z i k) = f (v i k)
      by_cases pi : p < i
      · rw [show z i = _ from ite_eq_left pi]
        apply remove_fixed _ pi
        rw [hv]
        exact h
      · rw [show z i = v i from ite_eq_right pi]

theorem orthogonal (symm : ∀ i j, g i j = g j i) (h : Frame (map f g) (map f e)) :
    ∃ z : Array A, (∀ i j, i ≠ j → gram g (z i) (z j) = 0) ∧ map f z = map f e := by
  obtain ⟨z,step,keep⟩ := orthogonal_step h 4 le_rfl
  refine ⟨z, ?_, keep⟩
  intro i j neq
  rcases lt_or_gt_of_ne neq with lt | gt
  · exact step i j i.isLt lt
  · exact (symmetric g symm _ _).trans (step j i j.isLt gt)

#print axioms orthogonal
end
end ToposProof.Gravity.Lorentz
