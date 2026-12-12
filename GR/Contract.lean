import GR.Koszul

/-! Contraction of the differential Bianchi identity, over an arbitrary commutative
ring. Neither dimension nor division by two enters the differential contraction. -/
namespace GR
variable {A : Type*} {I : Type*} [CommRing A] [Fintype I] [DecidableEq I]
  {g h : I → I → A}

/-- Skew-adjointness in the first two curvature slots survives raising both. -/
theorem raised_skew (m : Metric g h) (F : I → I → A)
    (ms : ∀ a b, (∑ c, g a c * F c b) + (∑ c, g b c * F c a) = 0)
    (u v : I) :
    (∑ b, h v b * F u b) = -(∑ b, h u b * F v b) := by
  calc
    _ = ∑ b, h v b * ∑ a, h u a * ∑ c, g a c * F c b := by
      exact Finset.sum_congr rfl fun b _ =>
        congrArg (h v b * ·) (raise_lower m (fun c => F c b) u).symm
    _ = -(∑ a, h u a * ∑ b, h v b * ∑ c, g b c * F c a) := by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [eq_neg_of_add_eq_zero_left (ms a b)]
      ring
    _ = _ := by
      exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ =>
        congrArg (h u a * ·) (raise_lower m (fun c => F c a) v))

/-- The contracted differential Bianchi identity. In an application, C is
the covariant derivative of a (1,3) curvature tensor. -/
theorem contracted_bianchi (m : Metric g h) (C : I → I → I → I → I → A)
    (cyc : ∀ k a b i j, C k a b i j + C i a b j k + C j a b k i = 0)
    (sk : ∀ k a b i j, C k a b i j = -C k a b j i)
    (ms : ∀ k a b i j, (∑ c, g a c * C k c b i j) + (∑ c, g b c * C k c a i j) = 0)
    (j : I) :
    2 * (∑ i, ∑ b, h i b * (∑ a, C i a b a j)) = ∑ i, ∑ b, h i b * (∑ a, C j a i a b) := by
  have mid (i a : I) : (∑ b, h i b * C a a b j i) = ∑ b, h a b * C a i b i j := by
    rw [raised_skew m (fun u v => C a u v j i) (fun u v => ms a u v j i) a i]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [← mul_neg, ← sk a i b i j]
  have mid_sum :
      (∑ i, ∑ b, h i b * (∑ a, C a a b j i)) = ∑ i, ∑ b, h i b * (∑ a, C i a b a j) := by
    simp only [Finset.mul_sum]
    calc
      _ = ∑ i, ∑ a, ∑ b, h i b * C a a b j i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, h a b * C a i b i j := by simp only [mid]; rw [Finset.sum_comm]
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have one (i b a : I) : C i a b a j + C a a b j i = C j a b a i := by
    have e := cyc i a b a j
    rw [sk j a b i a, ← sub_eq_add_neg] at e
    exact sub_eq_zero.mp e
  rw [two_mul]
  refine (congrArg (_ + ·) mid_sum).symm.trans ?_
  simp only [← Finset.sum_add_distrib, ← mul_add, one]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    by rw [m.invSymm i b]


/-- A skew-adjoint endomorphism has zero trace when two is invertible. -/
theorem trace_skew (m : Metric g h) {half : A} (two : half + half = 1) (F : I → I → A)
    (ms : ∀ a b, (∑ c, g a c * F c b) + (∑ c, g b c * F c a) = 0) :
    (∑ b, F b b) = 0 := by
  have diag (b : I) : (∑ a, h b a * ∑ c, g a c * F c b) = F b b :=
    raise_lower m (fun c => F c b) b
  have sumtwice : (∑ b, F b b) = -(∑ b, F b b) := by
    calc
      _ = ∑ b, ∑ a, h b a * ∑ c, g a c * F c b := by simp only [diag]
      _ = ∑ a, ∑ b, -(h a b * ∑ c, g b c * F c a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [m.invSymm b a, eq_neg_of_add_eq_zero_left (ms a b), mul_neg]
      _ = _ := by simp only [Finset.sum_neg_distrib, diag]
  calc
    _ = (half + half) * (∑ b, F b b) := by rw [two, one_mul]
    _ = _ := by rw [add_mul, ← mul_add, eq_neg_iff_add_eq_zero.mp sumtwice, mul_zero]

/-- Symmetry of Ricci follows from the first Bianchi identity and the two
skew symmetries. -/
theorem ricci_symmetric (m : Metric g h) {half : A} (two : half + half = 1)
    (R : I → I → I → I → A)
    (cyc : ∀ a b i j, R a b i j + R a i j b + R a j b i = 0)
    (sk : ∀ a b i j, R a b i j = -R a b j i)
    (ms : ∀ a b i j, (∑ c, g a c * R c b i j) + (∑ c, g b c * R c a i j) = 0)
    (i j : I) : ricci R i j = ricci R j i := by
  have term (a : I) : R a i a j + R a a j i = R a j a i := by
    have e := cyc a i a j
    rw [sk a j i a, ← sub_eq_add_neg] at e
    exact sub_eq_zero.mp e
  have tr : (∑ a, R a a j i) = 0 :=
    trace_skew m two (fun u v => R u v j i) (fun u v => ms u v j i)
  unfold ricci
  rw [← add_zero (∑ a, R a i a j), ← tr, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => term a

end GR
