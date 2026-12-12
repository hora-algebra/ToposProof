import GR.Derivative
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Skewness in the output and input slots of curvature and its derivative.
Only metric symmetry and compatibility enter here. Neither an inverse
metric nor torsion freedom is needed.
-/

namespace GR

variable {A : Type*} {I : Type*} [CommRing A] [Fintype I]
variable {g : I → I → A} {d : I → A → A} {Γ : I → I → I → A}

namespace Lowering

def lower (g : I → I → A) (a : I) (v : I → A) : A :=
  ∑ c, g a c * v c

def col (Γ : I → I → I → A) (i b c : I) : A := Γ c i b

def act (Γ : I → I → I → A) (i : I) (v : I → A) (c : I) : A :=
  ∑ e, Γ c i e * v e

def pair (g : I → I → A) (v w : I → A) : A :=
  ∑ c, v c * lower g c w

theorem pair_symm (sym : ∀ a b, g a b = g b a) (v w : I → A) :
    pair g v w = pair g w v := by
  simp only [pair, lower, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sym b a]
  ring

theorem diff_metric (sym : ∀ a b, g a b = g b a) (co : Compatible d g Γ) (k a b : I) :
    d k (g a b) = lower g a (col Γ k b) + lower g b (col Γ k a) := by
  rw [co k a b]
  unfold lower col
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [sym c b]
  ring

/-- Component form of the rule for differentiating the pairing with a basis vector. -/
theorem diff_lower (hd : Partial d) (co : Compatible d g Γ) (k a : I) (v : I → A) :
    d k (lower g a v) =
      lower g a (fun c ↦ d k (v c)) + lower g a (act Γ k v) + pair g (col Γ k a) v := by
  unfold pair col lower act
  simp only [hd.sum, hd.mul, co k a, Finset.sum_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  have swap : (∑ c, ∑ b, Γ b k a * g b c * v c) = ∑ b, ∑ c, Γ b k a * (g b c * v c) := by
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [swap]
  have compat : (∑ c, ∑ b, Γ b k c * g a b * v c) = ∑ b, ∑ c, g a b * (Γ b k c * v c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [compat]
  ring

theorem curvature_lower (hd : Partial d) (co : Compatible d g Γ) (a b i j : I) :
    lower g a (fun c ↦ curvature d Γ c b i j) =
      d i (lower g a (col Γ j b)) - d j (lower g a (col Γ i b)) -
        pair g (col Γ i a) (col Γ j b) + pair g (col Γ j a) (col Γ i b) := by
  rw [diff_lower hd co, diff_lower hd co]
  simp only [lower, curvature, col, act, Finset.sum_sub_distrib,
    mul_add, mul_sub, Finset.sum_add_distrib]
  ring

end Lowering

open Lowering

theorem curvature_metric_skew (sym : ∀ a b, g a b = g b a) (hd : Partial d)
    (co : Compatible d g Γ) (a b i j : I) :
    (∑ c, g a c * curvature d Γ c b i j) + (∑ c, g b c * curvature d Γ c a i j) = 0 := by
  change lower g a (fun c ↦ curvature d Γ c b i j) +
    lower g b (fun c ↦ curvature d Γ c a i j) = 0
  have commute := hd.comm i j (g a b)
  rw [diff_metric sym co j, diff_metric sym co i a b, hd.add, hd.add] at commute
  rw [curvature_lower hd co, curvature_lower hd co, pair_symm sym (col Γ i b) (col Γ j a),
    pair_symm sym (col Γ j b) (col Γ i a)]
  calc
    _ = (d i (lower g a (col Γ j b)) + d i (lower g b (col Γ j a))) -
      (d j (lower g a (col Γ i b)) + d j (lower g b (col Γ i a))) := by ring
    _ = 0 := sub_eq_zero.mpr commute

namespace Lowering

theorem weighted_lower (g : I → I → A) (a : I) (u : I → A) (f : I → I → A) :
    (∑ c, g a c * ∑ e, u e * f c e) = ∑ e, u e * lower g a (fun c ↦ f c e) := by
  simp only [lower, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Lowering commutes with taking the covariant derivative. -/
theorem covR_lower (hd : Partial d) (co : Compatible d g Γ) (R : I → I → I → I → A)
    (k a b i j : I) :
    lower g a (fun c ↦ covR d Γ R k c b i j) =
      d k (lower g a (fun c ↦ R c b i j)) -
      (∑ e, Γ e k a * lower g e (fun c ↦ R c b i j)) -
      (∑ e, Γ e k b * lower g a (fun c ↦ R c e i j)) -
      (∑ e, Γ e k i * lower g a (fun c ↦ R c b e j)) -
      (∑ e, Γ e k j * lower g a (fun c ↦ R c b i e)) := by
  rw [diff_lower hd co, ← weighted_lower g a (fun e ↦ Γ e k b) (fun c e ↦ R c e i j),
    ← weighted_lower g a (fun e ↦ Γ e k i) (fun c e ↦ R c b e j),
    ← weighted_lower g a (fun e ↦ Γ e k j) (fun c e ↦ R c b i e)]
  simp only [lower, covR, pair, act, col, Finset.sum_sub_distrib,
    mul_add, mul_sub, Finset.sum_add_distrib]
  ring

theorem covR_preserves_skew (hd : Partial d) (co : Compatible d g Γ) (R : I → I → I → I → A)
    (ms : ∀ a b i j, lower g a (fun c ↦ R c b i j) + lower g b (fun c ↦ R c a i j) = 0)
    (k a b i j : I) :
    lower g a (fun c ↦ covR d Γ R k c b i j) +
    lower g b (fun c ↦ covR d Γ R k c a i j) = 0 := by
  have sk (a b i j : I) := eq_neg_of_add_eq_zero_left (ms a b i j)
  rw [covR_lower hd co, covR_lower hd co, sk b a i j, hd.neg]
  have swap (u v : I) :
      (∑ e, Γ e k u * lower g v (fun c ↦ R c e i j)) =
      -(∑ e, Γ e k u * lower g e (fun c ↦ R c v i j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sk v e i j, mul_neg]
  rw [swap b a, swap a b]
  have swapI : (∑ e, Γ e k i * lower g b (fun c ↦ R c a e j)) =
      -(∑ e, Γ e k i * lower g a (fun c ↦ R c b e j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sk b a e j, mul_neg]
  have swapJ : (∑ e, Γ e k j * lower g b (fun c ↦ R c a i e)) =
      -(∑ e, Γ e k j * lower g a (fun c ↦ R c b i e)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sk b a i e, mul_neg]
  rw [swapI, swapJ]
  ring

end Lowering

theorem covR_metric_skew (sym : ∀ a b, g a b = g b a) (hd : Partial d)
    (co : Compatible d g Γ) (k a b i j : I) :
    (∑ c, g a c * covR d Γ (curvature d Γ) k c b i j) +
    (∑ c, g b c * covR d Γ (curvature d Γ) k c a i j) = 0 :=
  covR_preserves_skew hd co (curvature d Γ) (curvature_metric_skew sym hd co) k a b i j

end GR
