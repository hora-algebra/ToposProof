import GR.Derivative
import GR.Jacobi

/-! The algebraic and differential Bianchi identities in a commuting frame. -/

namespace GR

variable {A I : Type*} [CommRing A] [Fintype I]
variable (d : I → A → A) (Γ : I → I → I → A)

theorem curvature_skew (a b i j : I) :
    curvature d Γ a b i j = -curvature d Γ a b j i := by
  simp only [curvature, Finset.sum_sub_distrib]
  abel

theorem first_bianchi (ht : TorsionFree Γ) (a b i j : I) :
    curvature d Γ a b i j + curvature d Γ a i j b + curvature d Γ a j b i = 0 := by
  simp only [curvature, Finset.sum_sub_distrib, ht _ j b, ht _ i b, ht _ i j]
  abel

theorem covR_skew (hd : Partial d) (k a b i j : I) :
    covR d Γ (curvature d Γ) k a b i j = -covR d Γ (curvature d Γ) k a b j i := by
  rw [← add_eq_zero_iff_eq_neg, covR, covR, add_add_add_comm,
    curvature_skew d Γ a b i j, hd.neg, neg_add_cancel, zero_add, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro c _
  rw [curvature_skew d Γ c b i j, curvature_skew d Γ a c i j,
    curvature_skew d Γ a b c j, curvature_skew d Γ a b i c]
  ring

namespace Frame

/-- Apply the coordinate derivation entrywise. -/
def md (d : I → A → A) (i : I) (M : Matrix I I A) : Matrix I I A :=
  Matrix.of fun a b => d i (M a b)

/-- The connection one-form. -/
def omega (Γ : I → I → I → A) (i : I) : Matrix I I A :=
  Matrix.of fun a b => Γ a i b

omit [Fintype I] in
private theorem md_add (hd : Partial d) (i : I) (M N : Matrix I I A) :
    md d i (M + N) = md d i M + md d i N :=
  Matrix.ext fun _ _ => hd.add i _ _

omit [Fintype I] in
private theorem md_sub (hd : Partial d) (i : I) (M N : Matrix I I A) :
    md d i (M - N) = md d i M - md d i N :=
  Matrix.ext fun _ _ => hd.sub i _ _

private theorem md_mul (hd : Partial d) (i : I) (M N : Matrix I I A) :
    md d i (M * N) = md d i M * N + M * md d i N := by
  apply Matrix.ext
  intro a b
  simp only [md, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [hd.sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => hd.mul i _ _

omit [Fintype I] in
private theorem md_comm (hd : Partial d) (i j : I) (M : Matrix I I A) :
    md d i (md d j M) = md d j (md d i M) :=
  Matrix.ext fun _ _ => hd.comm i j _

theorem F_apply (a b i j : I) :
    F (md d) (omega Γ) i j a b = curvature d Γ a b i j := by
  simp only [F, md, omega, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, curvature, Finset.sum_sub_distrib]

/-- The adjoint connection omits the two form slots. Their corrections cancel
cyclically when the torsion vanishes. -/
private theorem covR_apply (k a b i j : I) :
    covR d Γ (curvature d Γ) k a b i j =
      adj (md d) (omega Γ) k (F (md d) (omega Γ) i j) a b -
      (∑ c, Γ c k i * curvature d Γ a b c j) -
      (∑ c, Γ c k j * curvature d Γ a b i c) := by
  simp only [covR, adj, md, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, F_apply, Finset.sum_sub_distrib]
  simp only [omega, Matrix.of_apply, mul_comm (curvature d Γ _ _ _ _)]
  abel

end Frame

open Frame in
theorem second_bianchi (hd : Partial d) (ht : TorsionFree Γ) (k a b i j : I) :
    covR d Γ (curvature d Γ) k a b i j + covR d Γ (curvature d Γ) i a b j k +
      covR d Γ (curvature d Γ) j a b k i = 0 := by
  have hm := cyclic (md d) (omega Γ) (md_add d hd) (md_sub d hd)
    (md_mul d hd) (md_comm d hd) k i j
  have he := congrArg (fun M : Matrix I I A => M a b) hm
  simp only [Matrix.add_apply, Matrix.zero_apply] at he
  rw [covR_apply, covR_apply, covR_apply]
  simp only [ht _ k i, ht _ k j, ht _ i j, curvature_skew d Γ a b i _,
    curvature_skew d Γ a b j _, curvature_skew d Γ a b k _, mul_neg, Finset.sum_neg_distrib]
  rw [← he]
  abel


omit [Fintype I] in
/-- Pair interchange is purely algebraic once both skew symmetries and
the first Bianchi identity hold. We use invertibility of two explicitly. -/
theorem pair_interchange (R : I → I → I → I → A)
    (half : A) (two : half + half = 1)
    (left : ∀ a b i j, R a b i j = -R b a i j)
    (right : ∀ a b i j, R a b i j = -R a b j i)
    (cyclic : ∀ a b i j, R a b i j + R a i j b + R a j b i = 0)
    (a b i j : I) : R a b i j = R i j a b := by
  have h₁ := cyclic a b i j
  have h₂ := cyclic b a i j
  have h₃ := cyclic i a b j
  have h₄ := cyclic j a b i
  rw [left b a] at h₂
  rw [left i a, right a i, neg_neg, left i b] at h₃
  rw [left j a, left j b, right b j, neg_neg, left j i] at h₄
  apply sub_eq_zero.mp
  calc
    _ = (half + half) * (R a b i j - R i j a b) := by rw [two, one_mul]
    _ = half * ((R a b i j + R a i j b + R a j b i)
          - (-R a b i j + R b i j a + R b j a i)
          - (R a i j b + -R b i j a + R i j a b)
          + (-R a j b i + R b j a i + -R i j a b)) := by ring
    _ = 0 := by rw [h₁, h₂, h₃, h₄]; simp

theorem curvature_pair_symmetry (g : I → I → A) (half : A) (two : half + half = 1)
    (ht : TorsionFree Γ) (hs : ∀ a b i j,
      (∑ c, g a c * curvature d Γ c b i j) + (∑ c, g b c * curvature d Γ c a i j) = 0)
    (a b i j : I) :
    (∑ c, g a c * curvature d Γ c b i j) = ∑ c, g i c * curvature d Γ c j a b := by
  refine pair_interchange (fun a b i j => ∑ c, g a c * curvature d Γ c b i j)
    half two (fun a b i j => eq_neg_of_add_eq_zero_left (hs a b i j)) ?_ ?_ a b i j
  · intro x y z w
    simp only [curvature_skew d Γ _ _ z w, mul_neg, Finset.sum_neg_distrib]
  · intro x y z w
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [← mul_add, first_bianchi d Γ ht, mul_zero, Finset.sum_const_zero]

end GR
