import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The integral form ∑ xᵢ² - ∑ m(i,j) xᵢ xⱼ of a finite array m of natural
numbers. The coefficients off the squares are nonpositive, so positivity on
nonzero vectors of natural numbers extends to all nonzero integral vectors. A
vector is then determined by its pairings with the coordinate vectors, and
these pairings are bounded by the value of the form. Hence only finitely many
integral vectors have a value below a given bound. -/
namespace ToposProof.Representations.Tits
open Finset
variable {ι : Type} [Fintype ι] (m : ι → ι → ℕ)

/-- The bilinear form, not symmetric in general. -/
def euler (x y : ι → ℤ) : ℤ := ∑ i, x i * y i - ∑ i, ∑ j, m i j * (x i * y j)

theorem euler_add_left (x y z : ι → ℤ) : euler m (x + y) z = euler m x z + euler m y z := by
  simp only [euler, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
  ring

theorem euler_add_right (x y z : ι → ℤ) : euler m x (y + z) = euler m x y + euler m x z := by
  simp only [euler, Pi.add_apply, mul_add, sum_add_distrib]
  ring

theorem euler_smul_left (c : ℤ) (x y : ι → ℤ) : euler m (c • x) y = c * euler m x y := by
  simp only [euler, Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem euler_smul_right (c : ℤ) (x y : ι → ℤ) : euler m x (c • y) = c * euler m x y := by
  simp only [euler, Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem euler_sub_left (x y z : ι → ℤ) : euler m (x - y) z = euler m x z - euler m y z :=
  eq_sub_of_add_eq (by rw [← euler_add_left, sub_add_cancel])

theorem euler_sub_right (x y z : ι → ℤ) : euler m x (y - z) = euler m x y - euler m x z :=
  eq_sub_of_add_eq (by rw [← euler_add_right, sub_add_cancel])

theorem euler_sum_right {κ : Type} (s : Finset κ) (x : ι → ℤ) (y : κ → ι → ℤ) :
    euler m x (∑ k ∈ s, y k) = ∑ k ∈ s, euler m x (y k) :=
  map_sum (AddMonoidHom.mk' (euler m x) (euler_add_right m x)) y s

theorem euler_sum_left {κ : Type} (s : Finset κ) (x : ι → ℤ) (y : κ → ι → ℤ) :
    euler m (∑ k ∈ s, y k) x = ∑ k ∈ s, euler m (y k) x :=
  map_sum (AddMonoidHom.mk' (fun z => euler m z x) (fun a b => euler_add_left m a b x)) y s

/-- The Tits form. -/
def tits (x : ι → ℤ) : ℤ := euler m x x

theorem tits_add (x y : ι → ℤ) :
    tits m (x + y) = tits m x + tits m y + (euler m x y + euler m y x) := by
  simp only [tits, euler_add_left, euler_add_right]
  ring

theorem tits_sub (x y : ι → ℤ) :
    tits m (x - y) = tits m x + tits m y - (euler m x y + euler m y x) := by
  simp only [tits, euler_sub_left, euler_sub_right]
  ring

theorem tits_smul (c : ℤ) (x : ι → ℤ) : tits m (c • x) = c ^ 2 * tits m x := by
  rw [tits, euler_smul_left, euler_smul_right, tits]
  ring

/-- A dimension vector read as an integral vector. -/
def cast (d : ι → ℕ) : ι → ℤ := fun i => d i

def pos (x : ι → ℤ) : ι → ℕ := fun i => (x i).toNat
def neg (x : ι → ℤ) : ι → ℕ := fun i => (-x i).toNat

theorem tits_parts (x : ι → ℤ) : tits m (cast (pos x)) + tits m (cast (neg x)) ≤ tits m x := by
  have split (i) : x i = cast (pos x) i - cast (neg x) i := by
    simp only [cast, pos, neg]; omega
  have cross (i) : cast (pos x) i * cast (neg x) i = 0 := by
    simp only [cast, pos, neg]
    rcases le_total (x i) 0 with h | h
    · rw [Int.toNat_of_nonpos h]; simp
    · rw [Int.toNat_of_nonpos (neg_nonpos.mpr h)]; simp
  have squares : ∑ i, x i * x i = ∑ i, cast (pos x) i * cast (pos x) i +
      ∑ i, cast (neg x) i * cast (neg x) i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [split i]
    linear_combination (-2 : ℤ) * cross i
  have products : ∑ i, ∑ j, (m i j : ℤ) * (x i * x j) ≤
      ∑ i, ∑ j, (m i j : ℤ) * (cast (pos x) i * cast (pos x) j) +
      ∑ i, ∑ j, (m i j : ℤ) * (cast (neg x) i * cast (neg x) j) := by
    simp only [← sum_add_distrib, ← mul_add]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
    have h : 0 ≤ cast (pos x) i * cast (neg x) j :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have k : 0 ≤ cast (neg x) i * cast (pos x) j :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    rw [split i, split j]
    linarith
  simp only [tits, euler]
  linarith

variable {m}

theorem tits_pos (h : ∀ d : ι → ℕ, d ≠ 0 → 0 < tits m (cast d)) {x : ι → ℤ} (hx : x ≠ 0) :
    0 < tits m x := by
  have nonneg (d : ι → ℕ) : 0 ≤ tits m (cast d) := by
    by_cases z : d = 0
    · subst z
      simp [tits, euler, cast]
    · exact (h d z).le
  have ne : pos x ≠ 0 ∨ neg x ≠ 0 := by
    by_contra n
    push Not at n
    apply hx
    funext i
    have p : (x i).toNat = 0 := congrFun n.1 i
    have q : (-x i).toNat = 0 := congrFun n.2 i
    change x i = 0
    omega
  refine lt_of_lt_of_le ?_ (tits_parts m x)
  rcases ne with n | n
  · exact add_pos_of_pos_of_nonneg (h _ n) (nonneg _)
  · exact add_pos_of_nonneg_of_pos (nonneg _) (h _ n)

theorem tits_finite (h : ∀ d : ι → ℕ, d ≠ 0 → 0 < tits m (cast d)) (c : ℤ) :
    {x : ι → ℤ | tits m x ≤ c}.Finite := by
  classical
  have nonneg (x : ι → ℤ) : 0 ≤ tits m x := by
    by_cases z : x = 0
    · subst z
      simp [tits, euler]
    · exact (tits_pos h z).le
  let e (i : ι) : ι → ℤ := Pi.single i 1
  let b (x : ι → ℤ) (i : ι) : ℤ := euler m x (e i) + euler m (e i) x
  have expand (x : ι → ℤ) : x = ∑ i, x i • e i := by
    funext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  have recover (x y : ι → ℤ) : euler m x y + euler m y x = ∑ i, y i * b x i := by
    conv_lhs => rw [expand y]
    rw [euler_sum_left, euler_sum_right, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [euler_smul_left, euler_smul_right, mul_add]
  have inj : Function.Injective b := by
    intro x y hxy
    by_contra ne
    have p := tits_pos h (sub_ne_zero.mpr ne)
    have z (i) : b (x - y) i = 0 := by
      have := congrFun hxy i
      simp only [b, euler_sub_left, euler_sub_right] at this ⊢
      linarith
    have r := recover (x - y) (x - y)
    simp only [z, mul_zero, sum_const_zero] at r
    unfold tits at p
    linarith
  refine Set.Finite.of_finite_image (f := b)
    ((Set.finite_Icc (fun i => -(c + tits m (e i))) (fun i => c + tits m (e i))).subset ?_)
    inj.injOn
  rintro _ ⟨x, hx, rfl⟩
  have hx : tits m x ≤ c := hx
  constructor <;> intro i
  · have := tits_add m x (e i)
    have := nonneg (x + e i)
    change -(c + tits m (e i)) ≤ euler m x (e i) + euler m (e i) x
    linarith
  · have := tits_sub m x (e i)
    have := nonneg (x - e i)
    change euler m x (e i) + euler m (e i) x ≤ c + tits m (e i)
    linarith

#print axioms tits_pos
#print axioms tits_finite
end ToposProof.Representations.Tits
