import GR.Tensor
import GR.Bianchi
import GR.Skew
import GR.Contract
import GR.Trace

namespace GR
variable {A : Type*} {I : Type*} [CommRing A] [Fintype I] [DecidableEq I]
  {d : I → A → A} {g h : I → I → A} {Γ : I → I → I → A} {half : A}

/-- This identity does not require 2 to be invertible. -/
theorem twice_div_ricci (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (tf : TorsionFree Γ) (j : I) :
    2 * div d Γ h (ricci (curvature d Γ)) j = d j (trace h (ricci (curvature d Γ))) := by
  rw [d_trace m hd co]
  unfold div
  simp only [cov_ricci hd]
  exact contracted_bianchi m _ (second_bianchi d Γ hd tf) (covR_skew d Γ hd)
    (covR_metric_skew m.symm hd co) j

/-- Keeping Λ variable makes the correction visible. -/
theorem div_einstein (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (tf : TorsionFree Γ) (two : half + half = 1) (Λ : A) (j : I) :
    div d Γ h (einstein g h (ricci (curvature d Γ)) half Λ) j = d j Λ := by
  unfold einstein
  rw [div_add_metric m hd co, hd.sub, hd.mul, hd.half two, zero_mul, zero_add,
    ← twice_div_ricci m hd co tf]
  have t : half * 2 = 1 := by rw [mul_two, two]
  rw [← mul_assoc, t, one_mul]
  ring

omit [DecidableEq I] in
theorem div_scale (hd : Partial d) (Γ : I → I → I → A) (h t : I → I → A)
    {κ : A} (c : ∀ i, d i κ = 0) (j : I) :
    div d Γ h (fun a b => κ * t a b) j = κ * div d Γ h t j := by
  have eq (i b : I) : cov2 d Γ (fun a l => κ * t a l) i b j = κ * cov2 d Γ t i b j := by
    unfold cov2
    rw [hd.mul, c, zero_mul, zero_add, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  unfold div
  simp only [eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

/-- In rings with infinitesimals a nonzero coupling need not be cancellable. -/
theorem field_balance (m : Metric g h) (hd : Partial d) (two : half + half = 1)
    {t : I → I → A} {Λ κ : A} (c : ∀ i, d i κ = 0)
    (sol : Field g h (ricci (curvature d (christoffel d g h half))) t half Λ κ) (j : I) :
    κ * div d (christoffel d g h half) h t j = d j Λ := by
  rw [← div_scale hd _ _ _ c]
  have E := div_einstein m hd (christoffel_compatible m d two)
    (christoffel_torsionFree m d half) two Λ j
  rw [show einstein g h _ half Λ = fun a b => κ * t a b from funext fun a => funext (sol a)] at E
  exact E

theorem energy_momentum (m : Metric g h) (hd : Partial d) (two : half + half = 1)
    {t : I → I → A} {Λ κ : A} (cl : ∀ i, d i Λ = 0) (ck : ∀ i, d i κ = 0)
    (unit : IsUnit κ)
    (sol : Field g h (ricci (curvature d (christoffel d g h half))) t half Λ κ) (j : I) :
    div d (christoffel d g h half) h t j = 0 := by
  apply unit.mul_right_inj.mp
  rw [field_balance m hd two ck sol, cl, mul_zero]

end GR
