import GR.Inverse

namespace GR
variable {A : Type*} {I : Type*} [CommRing A] [Fintype I]

def cov2 (d : I → A → A) (Γ : I → I → I → A) (t : I → I → A) (k i j : I) : A :=
  d k (t i j) - ∑ a, (Γ a k i * t a j + Γ a k j * t i a)

def div (d : I → A → A) (Γ : I → I → I → A) (h t : I → I → A) (j : I) : A :=
  ∑ i, ∑ b, h i b * cov2 d Γ t i b j

variable {d : I → A → A} {g h : I → I → A} {Γ : I → I → I → A}

/-- Taking the endomorphism trace cancels the upper and lower connection terms. -/
theorem cov_ricci (hd : Partial d) (Γ : I → I → I → A) (R : I → I → I → I → A)
    (k i j : I) : cov2 d Γ (ricci R) k i j = ∑ a, covR d Γ R k a i a j := by
  have cancel : (∑ a, ∑ c, Γ a k c * R c i a j) = ∑ a, ∑ c, Γ c k a * R a i c j := by
    rw [Finset.sum_comm]
  unfold cov2 ricci covR
  simp only [hd.sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [cancel, Finset.sum_comm (f := fun a c => Γ a k i * R c a c j),
              Finset.sum_comm (f := fun a c => Γ a k j * R c i c a)]
  ring

theorem cov_add_metric (hd : Partial d) (co : Compatible d g Γ)
    (t : I → I → A) (f : A) (k i j : I) :
    cov2 d Γ (fun a b => t a b + f * g a b) k i j =
    cov2 d Γ t k i j + d k f * g i j := by
  unfold cov2
  rw [hd.add, hd.mul, co, Finset.mul_sum]
  have split : (∑ a, (Γ a k i * (t a j + f * g a j) + Γ a k j * (t i a + f * g i a))) =
      (∑ a, (Γ a k i * t a j + Γ a k j * t i a)) +
      ∑ a, f * (Γ a k i * g a j + Γ a k j * g i a) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [split]
  ring

variable [DecidableEq I]

theorem div_add_metric (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (t : I → I → A) (f : A) (j : I) :
    div d Γ h (fun a b => t a b + f * g a b) j = div d Γ h t j + d j f := by
  unfold div
  simp only [cov_add_metric hd co, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  convert lower_raise m (fun i => d i f) j using 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by
    rw [m.symm j b, m.invSymm b i]
    ring

theorem d_trace (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (t : I → I → A) (j : I) :
    d j (trace h t) = ∑ i, ∑ b, h i b * cov2 d Γ t j i b := by
  have fst : (∑ i, ∑ b, ∑ a, Γ i j a * h a b * t i b) =
      ∑ i, ∑ b, ∑ a, h i b * (Γ a j i * t a b) := by
    calc
      _ = ∑ b, ∑ a, ∑ i, Γ i j a * h a b * t i b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm (f := fun i b => ∑ a, h i b * (Γ a j i * t a b))]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun i _ => by ring
  have snd : (∑ i, ∑ b, ∑ a, Γ b j a * h i a * t i b) =
      ∑ i, ∑ b, ∑ a, h i b * (Γ a j b * t i a) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  unfold trace cov2
  simp only [hd.sum, hd.mul, inverse_compatible m hd co, neg_mul, Finset.sum_mul,
    add_mul, mul_sub, Finset.mul_sum, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [fst, snd]
  ring
end GR
