import GR.PerfectPairing
import Mathlib.Algebra.DualNumber

/-!
# Differentiating the pairing along a vector

A ring-level calculation for the connector. The tangent vectors in the
two argument slots may themselves vary along the base path.
-/
namespace GR.PerfectPairing
open TrivSqZeroExt
open scoped DualNumber
variable {I R : Type*} [Fintype I] [CommRing R]

def mv (B : I → I → R) (v : I → R) (i : I) := ∑ j, B i j * v j

theorem gram_gradient (B g t : I → I → R)
    (h : ∀ i j, t i j = ∑ k, (B k i * g k j + B k j * g i k)) (v w : I → R) :
    gram t v w = gram g (mv B v) w + gram g v (mv B w) := by
  have e : (∑ i, ∑ j, ∑ k, v i * w j * (B k i * g k j)) =
      ∑ k, ∑ j, ∑ i, B k i * v i * w j * g k j := by
    rw [Finset.sum_comm]
    conv => rhs; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have f : (∑ i, ∑ j, ∑ k, v i * w j * (B k j * g i k)) =
      ∑ i, ∑ k, ∑ j, v i * (B k j * w j) * g i k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [gram, h, mv, Finset.mul_sum, Finset.sum_mul, mul_add,
    Finset.sum_add_distrib, e, f]

theorem gram_slope (B g : I → I → R) (t : I → I → R[ε])
    (h0 : ∀ i j, (t i j).fst = g i j)
    (h1 : ∀ i j, (t i j).snd = ∑ k, (B k i * g k j + B k j * g i k))
    (v w : I → R[ε]) :
    (gram t v w).snd =
      gram g (fun i => (v i).snd + mv B (fun j => (v j).fst) i) (fun i => (w i).fst) +
      gram g (fun i => (v i).fst) (fun i => (w i).snd + mv B (fun j => (w j).fst) i) := by
  have e := gram_gradient B g (fun i j => (t i j).snd) h1 (fun i => (v i).fst)
    (fun i => (w i).fst)
  unfold gram at e
  simp only [gram, snd_sum, DualNumber.snd_mul, fst_mul, h0, add_mul, mul_add,
    Finset.sum_add_distrib, e]
  ring

theorem mv_eq (Γ : I → I → I → R) (v w : I → R) (a : I) :
    mv (fun k j => ∑ i, Γ k i j * v i) w a = gram (Γ a) v w := by
  simp only [mv, gram, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem compatible_dir {S : Type*} [CommRing S] {d : I → S → S}
    {G : I → I → S} {Γ : I → I → I → S} (h : Compatible d G Γ)
    (f : S →+* R) (v : I → R) (i j : I) :
    (∑ k, v k * f (d k (G i j))) =
    ∑ a, ((∑ k, f (Γ a k i) * v k) * f (G a j) +
      (∑ k, f (Γ a k j) * v k) * f (G i a)) := by
  simp only [h _ i j, map_sum, map_add, map_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

end GR.PerfectPairing
