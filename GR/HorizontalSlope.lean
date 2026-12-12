import GR.PairingSlope
import GR.Tensor

/-!
# Differentiating a tensor along two parallel arguments

This calculation does not assume the bilinear tensor is symmetric.
It therefore applies to both a stress tensor and an electromagnetic
two-form. The directional slope is evaluated after arbitrary scalar
extension.
-/
namespace GR.PerfectPairing
open TrivSqZeroExt
open scoped DualNumber
variable {I R S : Type*} [Fintype I] [CommRing R] [CommRing S]

theorem gram_horizontal (B g : I → I → R) (t : I → I → R[ε])
    (base : ∀ i j, (t i j).fst = g i j) (v w : I → R[ε])
    (hv : ∀ i, (v i).snd = -mv B (fun j => (v j).fst) i)
    (hw : ∀ i, (w i).snd = -mv B (fun j => (w j).fst) i) :
    (gram t v w).snd =
      gram (fun i j => (t i j).snd - ∑ k, (B k i * g k j + B k j * g i k))
        (fun i => (v i).fst) (fun i => (w i).fst) := by
  let c := fun i j => ∑ k, (B k i * g k j + B k j * g i k)
  have e := gram_gradient B g c (fun _ _ => rfl) (fun i => (v i).fst) (fun i => (w i).fst)
  have l (z : I → I → R) (a b : I → R) :
      gram (fun i j => z i j - c i j) a b = gram z a b - gram c a b := by
    simp only [gram,mul_sub,Finset.sum_sub_distrib]
  rw [l,e]
  simp only [gram,snd_sum,DualNumber.snd_mul,fst_mul,hv,hw,base,add_mul,
    mul_neg,neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  ring

theorem direction_cov2 (d : I → S → S) (Γ : I → I → I → S)
    (T : I → I → S) (f : S →+* R) (u : I → R) (i j : I) :
    (∑ k, u k * f (d k (T i j))) -
      (∑ a, ((∑ k, f (Γ a k i) * u k) * f (T a j) +
        (∑ k, f (Γ a k j) * u k) * f (T i a))) =
      ∑ k, u k * f (cov2 d Γ T k i j) := by
  simp only [cov2,map_sub,map_sum,map_add,map_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

theorem gram_rotate (C : I → I → I → R) (u v w : I → R) :
    gram (fun i j => ∑ k, u k * C k i j) v w =
      gram (fun k i => ∑ j, C k i j * w j) u v := by
  simp only [gram,Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

end GR.PerfectPairing
