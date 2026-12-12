import GR.Tensor
import GR.Trace

/-! Maxwell stress in units with unit proportionality factor. The convention for
the current covector is Jₐ = ∇ⁱ Fᵢₐ. The closedness equation can be given either
with covariant or with coordinate derivatives in a torsion-free frame. -/
namespace GR
variable {A : Type*} {I : Type*} [CommRing A] [Fintype I]

def cotangentPair (h : I → I → A) (u v : I → A) : A :=
  ∑ a, ∑ b, h a b * (u a * v b)

def maxwellSq (h F : I → I → A) (i j : I) : A := cotangentPair h (F i) (F j)

def maxwellStress (g h F : I → I → A) (half : A) (i j : I) : A :=
  maxwellSq h F i j + (-(half * half * trace h (maxwellSq h F))) * g i j

variable {d : I → A → A} {g h F : I → I → A} {Γ : I → I → I → A} {half : A}

theorem cov2_skew (hd : Partial d) (Γ : I → I → I → A)
    (alt : ∀ i j, F i j = -F j i) (k i j : I) :
    cov2 d Γ F k i j = -cov2 d Γ F k j i := by
  have eq : (∑ a, (Γ a k i * F a j + Γ a k j * F i a)) =
      -(∑ a, (Γ a k j * F a i + Γ a k i * F j a)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [alt a j, alt i a]; ring
  unfold cov2
  rw [eq, alt i j, hd.neg]
  ring

theorem maxwell_closed_iff (tf : TorsionFree Γ) (alt : ∀ i j, F i j = -F j i)
    (d : I → A → A) :
    (∀ i j k, cov2 d Γ F i j k + cov2 d Γ F j k i + cov2 d Γ F k i j = 0) ↔
    (∀ i j k, d i (F j k) + d j (F k i) + d k (F i j) = 0) := by
  have cyc (i j k : I) :
      cov2 d Γ F i j k + cov2 d Γ F j k i + cov2 d Γ F k i j =
      d i (F j k) + d j (F k i) + d k (F i j) := by
    have z : (∑ a, (Γ a i j * F a k + Γ a i k * F j a)) +
        (∑ a, (Γ a j k * F a i + Γ a j i * F k a)) +
        (∑ a, (Γ a k i * F a j + Γ a k j * F i a)) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun a _ => by
        rw [tf a i j, tf a j k, tf a k i, alt a k, alt a i, alt a j]
        ring
    unfold cov2
    rw [sub_add_sub_comm, sub_add_sub_comm, z, sub_zero]
  simp only [cyc]

variable [DecidableEq I]

theorem cotangentPair_symm (m : Metric g h) (u v : I → A) :
    cotangentPair h u v = cotangentPair h v u := by
  unfold cotangentPair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    by rw [m.invSymm a b, mul_comm (u a)]

theorem maxwellStress_symm (m : Metric g h) (F : I → I → A) (half : A) (i j : I) :
    maxwellStress g h F half i j = maxwellStress g h F half j i := by
  unfold maxwellStress maxwellSq
  rw [cotangentPair_symm m (F i) (F j), m.symm i j]

theorem maxwellStress_trace_zero (m : Metric g h) (two : half + half = 1)
    (dim : Fintype.card I = 4) (F : I → I → A) :
    trace h (maxwellStress g h F half) = 0 := by
  let t := maxwellSq h F
  let c := -(half * half * trace h t)
  have four : 4 * (half * half) = 1 := by
    calc
      _ = (half + half) * (half + half) := by ring
      _ = 1 := by rw [two, one_mul]
  calc
    _ = trace h t + c * trace h g := by
      rw [← trace_scale]
      change trace h (fun i j => t i j + c * g i j) = _
      simp only [trace, mul_add, Finset.sum_add_distrib]
    _ = trace h t - 4 * (half * half) * trace h t := by
      rw [trace_metric m, dim, Nat.cast_ofNat]
      unfold c
      ring
    _ = 0 := by rw [four, one_mul, sub_self]

theorem cov2_maxwellSq (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (F : I → I → A) (k i j : I) :
    cov2 d Γ (maxwellSq h F) k i j =
      cotangentPair h (cov2 d Γ F k i) (F j) + cotangentPair h (cov2 d Γ F k j) (F i) := by
  rw [cotangentPair_symm m (cov2 d Γ F k j) (F i)]
  have dp : d k (maxwellSq h F i j) =
      ∑ a, ∑ b, h a b * cov2 d Γ (fun u v => F i u * F j v) k a b :=
    d_trace m hd co _ k
  rw [cov2, dp]
  have moved : (∑ x, (Γ x k i * maxwellSq h F x j + Γ x k j * maxwellSq h F i x)) =
      ∑ a, ∑ b, h a b * ∑ x, (Γ x k i * (F x a * F j b) + Γ x k j * (F i a * F x b)) := by
    unfold maxwellSq cotangentPair
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
  rw [moved]
  unfold cotangentPair
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← mul_add, ← mul_sub]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg (h a b * ·) ?_
  unfold cov2
  rw [hd.mul, sub_mul, mul_sub, sub_add_sub_comm, sub_sub, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun x _ => by ring)

omit [DecidableEq I] in
private theorem swap_pairs (h : I → I → A) (T : I → I → I → I → A) :
    (∑ i, ∑ b, h i b * ∑ a, ∑ c, h a c * T i b a c) =
    (∑ a, ∑ c, h a c * ∑ i, ∑ b, h i b * T i b a c) := by
  simp only [Finset.mul_sum]
  have flip (u v : I → I → I → I → A) (eq : ∀ a b c e, u a b c e = v c e a b) :
      (∑ a, ∑ b, ∑ c, ∑ e, u a b c e) = ∑ c, ∑ e, ∑ a, ∑ b, v c e a b := by
    have one (a : I) : (∑ b, ∑ c, ∑ e, u a b c e) = ∑ c, ∑ e, ∑ b, v c e a b := by
      simp only [eq]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    simp only [one]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  apply flip
  intro i b a c
  ring

omit [DecidableEq I] in
private theorem current_term (d : I → A → A) (Γ : I → I → I → A) (h F : I → I → A)
    (j : I) :
    (∑ i, ∑ b, h i b * cotangentPair h (cov2 d Γ F i b) (F j)) =
      cotangentPair h (div d Γ h F) (F j) := by
  unfold cotangentPair div
  rw [swap_pairs h (fun i b a c => cov2 d Γ F i b a * F j c)]
  simp only [Finset.sum_mul, mul_assoc]

private theorem mixed_term (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (two : half + half = 1) (alt : ∀ i j, F i j = -F j i)
    (closed : ∀ i j k, cov2 d Γ F i j k + cov2 d Γ F j k i + cov2 d Γ F k i j = 0)
    (j : I) :
    (∑ i, ∑ b, h i b * cotangentPair h (cov2 d Γ F i j) (F b)) =
    half * half * d j (trace h (maxwellSq h F)) := by
  let C := cov2 d Γ F
  let B := ∑ i, ∑ b, h i b * cotangentPair h (C i j) (F b)
  let L := ∑ i, ∑ b, h i b * cotangentPair h (C j i) (F b)
  have dL : d j (trace h (maxwellSq h F)) = L + L := by
    have snd : (∑ i, ∑ b, h i b * cotangentPair h (C j b) (F i)) = L := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by rw [m.invSymm i b]
    rw [d_trace m hd co]
    simp only [cov2_maxwellSq m hd co, mul_add, Finset.sum_add_distrib]
    exact congrArg (L + ·) snd
  have sk : ∀ k u v, C k u v = -C k v u := cov2_skew hd Γ alt
  have cyc (i a : I) : C i j a + C a i j = C j i a := by
    have eq : C i j a + C j a i + C a i j = 0 := closed i j a
    rw [add_right_comm, sk j a i, ← sub_eq_add_neg] at eq
    exact sub_eq_zero.mp eq
  have dbl : B + B = L := by
    have flip : B = ∑ i, ∑ b, h i b * ∑ a, ∑ c, h a c * (C a i j * F b c) := by
      unfold B cotangentPair
      rw [swap_pairs h (fun i b a c => C i j a * F b c)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => congrArg (h i b * ·) ?_
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
        rw [sk a j i, alt c b, neg_mul_neg]
    refine (congrArg (B + ·) flip).trans ?_
    unfold B L cotangentPair
    simp only [← Finset.sum_add_distrib, ← mul_add, ← add_mul, cyc]
  have halve (x : A) : half * (x + x) = x := by rw [mul_add, ← add_mul, two, one_mul]
  rw [dL, mul_assoc, halve, ← dbl, halve]

/-- For the convention Jₐ = ∇ⁱ Fᵢₐ, the divergence of the electromagnetic
stress is Fⱼᵃ Jₐ. Only the homogeneous Maxwell equation is needed. -/
theorem div_maxwell_stress (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (two : half + half = 1) (alt : ∀ i j, F i j = -F j i)
    (closed : ∀ i j k, cov2 d Γ F i j k + cov2 d Γ F j k i + cov2 d Γ F k i j = 0)
    (j : I) :
    div d Γ h (maxwellStress g h F half) j = cotangentPair h (div d Γ h F) (F j) := by
  unfold maxwellStress
  rw [div_add_metric m hd co, hd.neg, hd.mul, hd.mul, hd.half two]
  rw [div]
  simp only [cov2_maxwellSq m hd co, mul_add, Finset.sum_add_distrib]
  rw [current_term, mixed_term m hd co two alt closed]
  ring

theorem maxwell_conservation (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (two : half + half = 1) (alt : ∀ i j, F i j = -F j i)
    (closed : ∀ i j k, cov2 d Γ F i j k + cov2 d Γ F j k i + cov2 d Γ F k i j = 0)
    (free : ∀ i, div d Γ h F i = 0) (j : I) :
    div d Γ h (maxwellStress g h F half) j = 0 := by
  rw [div_maxwell_stress m hd co two alt closed]
  simp [cotangentPair, free]

end GR
