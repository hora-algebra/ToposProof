import GR.FlowKinematics
import GR.Tensor

/-!
# Divergence of the perfect fluid stress

With signature (-,+,+,+), the lower-index stress is
(e+p) u♭ ⊗ u♭ + p g. No equation of state, division by e+p, or positivity
hypothesis is needed for this identity.
-/
namespace GR.Flow
open LocalFields PerfectPairing
variable {I R : Type*} [Fintype I] [CommRing R] {d : I → R → R}
  {Γ : I → I → I → R} {g h : I → I → R}

def stress (g : I → I → R) (u : I → R) (e p : R) (i j : I) :=
  lower g u i * ((e+p) * lower g u j) + p * g i j

theorem stress_symm (sym : ∀ i j, g i j = g j i) (u : I → R) (e p : R) (i j : I) :
    stress g u e p i j = stress g u e p j i := by
  rw [stress,stress,sym i j]
  ring

theorem cov_product (hd : Partial d) (Γ : I → I → I → R) (v w : I → R) (k i j : I) :
    cov2 d Γ (fun a b => v a * w b) k i j =
      covector d Γ v k i * w j + v i * covector d Γ w k j := by
  simp only [cov2,covector,hd.mul,Finset.sum_add_distrib,sub_mul,mul_sub,Finset.mul_sum,
    Finset.sum_mul,mul_assoc,mul_left_comm (v i)]
  ring

theorem cov_scale (hd : Partial d) (Γ : I → I → I → R) (r : R) (v : I → R) (k j : I) :
    covector d Γ (fun a => r * v a) k j = d k r * v j + r * covector d Γ v k j := by
  simp only [covector,hd.mul,mul_sub,Finset.mul_sum,mul_left_comm r]
  ring

variable [DecidableEq I]

theorem div_product (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (u v : I → R) (j : I) :
    div d Γ h (fun a b => lower g u a * v b) j =
      expansion d Γ u * v j + ∑ k, u k * covector d Γ v k j := by
  unfold div expansion
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cov_product hd, nabla_lower hd co]
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,lower,raise_lower m]

theorem div_stress (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (u : I → R) (e p : R) (j : I) :
    div d Γ h (stress g u e p) j =
      (der d u e + (e+p) * expansion d Γ u) * lower g u j +
      ((e+p) * lower g (nabla d Γ u u) j + d j p + der d u p * lower g u j) := by
  unfold stress
  rw [div_add_metric m hd co, div_product m hd co,lower_nabla]
  simp only [cov_scale hd,nabla_lower hd co,hd.add]
  simp only [der,Finset.mul_sum,Finset.sum_mul,mul_add,add_mul,
    Finset.sum_add_distrib,mul_assoc,mul_left_comm e,mul_left_comm p]
  ring

end GR.Flow
