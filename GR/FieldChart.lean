import GR.ChartDefs

/-! Covariance of contractions, the Einstein tensor and the field equation. -/

namespace GR

variable {A B I : Type*} [CommRing A] [CommRing B] [Fintype I] [DecidableEq I]
variable {d : I → A → A} {D : I → B → B} {f : A →+* B} {J K : I → I → B}
variable {R : I → I → I → I → A} {R' : I → I → I → I → B}

/-- Contract a pair of indices transformed by inverse matrices. -/
private theorem pair_columns (jk : ∀ a b, ∑ i, J a i * K i b = if a = b then 1 else 0)
    (u v : I → B) :
    ∑ i, (∑ a, J a i * u a) * (∑ b, K i b * v b) = ∑ a, u a * v a := by
  have one (a : I) : ∑ i, J a i * (∑ b, K i b * v b) = v a := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, jk]
    simp
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = u a * (∑ i, J a i * (∑ b, K i b * v b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [one]

omit [DecidableEq I] in
private theorem pull_last (f : A →+* B) (J : I → I → B) (t : I → I → A) (i j : I) :
    pull f J t i j = ∑ b, J b j * (∑ a, J a i * f (t a b)) := by
  unfold pull
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [DecidableEq I] in
private theorem pullInv_last (f : A →+* B) (K : I → I → B) (h : I → I → A) (i j : I) :
    pullInv f K h i j = ∑ b, K j b * (∑ a, K i a * f (h a b)) :=
  pull_last f (fun a i ↦ K i a) h i j

omit [DecidableEq I] in
private theorem pullInv_first (f : A →+* B) (K : I → I → B) (h : I → I → A) (i j : I) :
    pullInv f K h i j = ∑ a, K i a * (∑ b, K j b * f (h a b)) := by
  simp only [pullInv, Finset.mul_sum, mul_assoc]

theorem trace_chart (ch : Chart d D f J K) (h t : I → I → A) :
    trace (pullInv f K h) (pull f J t) = f (trace h t) := by
  have inner (i : I) : ∑ j, pullInv f K h i j * pull f J t i j =
      ∑ b, (∑ a, J a i * f (t a b)) * (∑ a, K i a * f (h a b)) := by
    simp_rw [mul_comm (pullInv f K h i _), pull_last, pullInv_last]
    exact pair_columns ch.jk _ _
  unfold trace
  simp only [inner]
  rw [Finset.sum_comm]
  simp only [pair_columns ch.jk, map_sum, map_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm (f (t _ _))]


omit [DecidableEq I] in
private theorem pull_symm (f : A →+* B) (J : I → I → B) (t : I → I → A)
    (s : ∀ a b, t a b = t b a) (i j : I) : pull f J t i j = pull f J t j i := by
  unfold pull
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [s a b, mul_comm (J a i)]

theorem metric_chart (ch : Chart d D f J K) {g h : I → I → A} (m : Metric g h) :
    Metric (pull f J g) (pullInv f K h) := by
  refine ⟨pull_symm f J g m.symm, pull_symm f (fun a i ↦ K i a) h m.invSymm, ?_⟩
  intro i j
  have reduce (a : I) : ∑ b, f (g a b) * (∑ c, K j c * f (h b c)) = K j a := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (f (g _ _)) (K _ _), ← Finset.mul_sum, ← map_mul, ← map_sum, m.inv]
    simp [apply_ite f]
  calc
    _ = ∑ b, (∑ a, J a i * f (g a b)) * (∑ c, K j c * f (h b c)) := by
      simp_rw [pull_last, pullInv_first]
      exact pair_columns ch.jk _ _
    _ = ∑ a, K j a * J a i := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, reduce, mul_comm (J _ i)]
    _ = _ := by simp only [ch.kj, eq_comm (a := j) (b := i)]

private theorem contract_chart (ch : Chart d D f J K) (U V : I → I → B)
    (tr : ∀ a i, ∑ l, J a l * U l i = ∑ c, J c i * V a c) :
    ∑ i, U i i = ∑ a, V a a := by
  calc
    _ = ∑ i, ∑ a, K i a * (∑ l, J a l * U l i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, ch.kj]
      simp
    _ = ∑ a, V a a := by
      simp_rw [tr]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [mul_comm (K _ a) (J _ _), ← Finset.sum_mul, ch.jk]
      simp

theorem ricci_chart (ch : Chart d D f J K)
    (tr : ∀ a p i j, ∑ l, J a l * R' l p i j =
      ∑ b, ∑ c, ∑ e, J b p * J c i * J e j * f (R a b c e)) :
    ricci R' = pull f J (ricci R) := by
  funext p j
  let V (a c : I) := ∑ b, ∑ e, J b p * J e j * f (R a b c e)
  calc
    _ = ∑ a, V a a := by
      apply contract_chart ch (fun l i ↦ R' l p i j) V
      intro a i
      rw [tr, Finset.sum_comm]
      simp only [V, Finset.mul_sum, mul_assoc, mul_left_comm (J _ p) (J _ i)]
    _ = _ := by
      unfold V pull ricci
      simp only [map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]


theorem einstein_chart (ch : Chart d D f J K) (g h r : I → I → A) (half Λ : A) :
    einstein (pull f J g) (pullInv f K h) (pull f J r) (f half) (f Λ) =
    pull f J (einstein g h r half Λ) := by
  funext i j
  unfold einstein
  rw [trace_chart ch]
  simp only [pull, map_add, map_mul, map_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem field_chart (ch : Chart d D f J K) {g h r t : I → I → A} {half Λ κ : A}
    (hf : Field g h r t half Λ κ) :
    Field (pull f J g) (pullInv f K h) (pull f J r) (pull f J t) (f half) (f Λ) (f κ) := by
  intro i j
  rw [einstein_chart ch]
  unfold Field at hf
  simp only [pull, hf, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring


private theorem unpull (ch : Chart d D f J K) (t : I → I → A) (a b : I) :
    ∑ i, K i a * (∑ j, K j b * pull f J t i j) = f (t a b) := by
  have recover (u : I → B) (x : I) : ∑ i, K i x * (∑ c, J c i * u c) = u x := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_comm (K _ x) (J _ _), ← Finset.sum_mul, ch.jk]
    simp
  simp only [pull_last, recover]

/-- Equality of pulled tensors recovers equality after extending scalars. -/
theorem pull_reflect (ch : Chart d D f J K) {u v : I → I → A}
    (eq : pull f J u = pull f J v) (a b : I) : f (u a b) = f (v a b) := by
  rw [← unpull ch u a b, ← unpull ch v a b, eq]

theorem field_reflect (ch : Chart d D f J K) {g h r t : I → I → A} {half Λ κ : A}
    (hf : Field (pull f J g) (pullInv f K h) (pull f J r) (pull f J t) (f half) (f Λ) (f κ))
    (a b : I) : f (einstein g h r half Λ a b) = f (κ * t a b) := by
  apply pull_reflect ch (u := einstein g h r half Λ) (v := fun i j ↦ κ * t i j) _ a b
  funext i j
  rw [← einstein_chart ch, hf i j]
  simp only [pull, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

end GR
