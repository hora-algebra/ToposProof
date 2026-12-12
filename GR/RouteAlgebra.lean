import GR.PairingSlope

/-!
# Mixed coefficient of two horizontal extensions

The mixed velocity of the base square contributes to each route, with
the same sign. It cancels in their difference. No condition that the
square was made out of commuting vector fields is needed.
-/
namespace GR.Route
open PerfectPairing TrivSqZeroExt
open scoped DualNumber

variable {I R : Type*} [Fintype I] [CommRing R]
  (Γ : I → I → I → R) (D : I → I → I → I → R) (v w b t : I → R)

/-- A contraction with the velocity, followed by action on the vector. -/
def coeff (i j : I) := ∑ k, Γ i k j * v k
def times : I → R := mv (coeff Γ v) w

/-- The directional derivative of the coefficients, excluding the
variation of the velocity. The indices of D are (derivative, output,
first input, second input). -/
def rate (i j : I) := ∑ l, (∑ k, v k * D k i l j) * w l

def corner (i : I) :=
  times Γ w (times Γ v t) i - mv (rate D v w) t i - times Γ b t i

theorem times_gram (i : I) : times Γ v w i = gram (Γ i) v w := mv_eq _ _ _ _

theorem coeff_snd (P : I → I → I → R[ε]) (u : I → R[ε])
    (e : ∀ i j k, (P i j k).fst = Γ i j k)
    (d : ∀ i j k, (P i j k).snd = ∑ l, v l * D l i j k)
    (a : ∀ i, (u i).fst = w i) (m : ∀ i, (u i).snd = b i) (i j : I) :
    (coeff P u i j).snd = rate D v w i j + coeff Γ b i j := by
  simp only [coeff, rate, snd_sum, DualNumber.snd_mul, e, d, a, m,
    Finset.sum_add_distrib, add_comm]

theorem times_fst (P : I → I → I → R[ε]) (u s : I → R[ε])
    (e : ∀ i j k, (P i j k).fst = Γ i j k)
    (a : ∀ i, (u i).fst = w i) (n : ∀ i, (s i).fst = t i) (i : I) :
    (times P u s i).fst = times Γ w t i := by
  simp only [times,mv,coeff,fst_sum,fst_mul,e,a,n]

theorem times_snd (P : I → I → I → R[ε]) (u s : I → R[ε])
    (e : ∀ i j k, (P i j k).fst = Γ i j k)
    (d : ∀ i j k, (P i j k).snd = ∑ l, v l * D l i j k)
    (a : ∀ i, (u i).fst = w i) (m : ∀ i, (u i).snd = b i)
    (n : ∀ i, (s i).fst = t i)
    (r : ∀ i, (s i).snd = -times Γ v t i) (i : I) :
    -(times P u s i).snd = corner Γ D v w b t i := by
  have f (j : I) : (coeff P u i j).fst = coeff Γ w i j := by
    simp only [coeff, fst_sum, fst_mul,e,a]
  have h := coeff_snd Γ D v w b P u e d a m
  change -(∑ j, coeff P u i j * s j).snd = _
  simp only [snd_sum, DualNumber.snd_mul, f, h, r, n, add_mul, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  unfold corner
  change -(-(times Γ w (times Γ v t) i) + (mv (rate D v w) t i + times Γ b t i)) = _
  ring

def riem (a j k l : I) :=
  D k a l j - D l a k j + ∑ c, (Γ a k c * Γ c l j - Γ a l c * Γ c k j)

private theorem double (a : I) :
    times Γ v (times Γ w t) a =
      ∑ k, ∑ l, v k * w l * (∑ j, (∑ c, Γ a k c * Γ c l j) * t j) := by
  simp only [times, mv, coeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv => lhs; arg 2; ext j; rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv => lhs; arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c _ => by ring

private theorem diff (a : I) :
    mv (rate D v w) t a =
      ∑ k, ∑ l, v k * w l * (∑ j, D k a l j * t j) := by
  simp only [mv, rate, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv => lhs; arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem difference (a : I) :
    corner Γ D w v b t a - corner Γ D v w b t a =
      ∑ k, ∑ l, v k * w l * (∑ j, riem Γ D a j k l * t j) := by
  rw [corner, corner, double, double, diff, diff]
  rw [Finset.sum_comm (f:=fun l k => w l * v k * ∑ j, D l a k j * t j)]
  rw [Finset.sum_comm (f:=fun l k => w l * v k * ∑ j, (∑ c, Γ a l c * Γ c k j) * t j)]
  simp only [riem, add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_comm (w _) (v _)]
  ring

end GR.Route
