import GR.FluidStress

/-!
# Energy and momentum equations

The projection parallel to the unit velocity gives energy balance.
The orthogonal projection gives the relativistic Euler equation. The
two equations together are exactly stress conservation. In the dust
case a unit density factor can be cancelled to recover free fall.
-/
namespace GR.Flow
open LocalFields PerfectPairing
variable {I R : Type*} [Fintype I] [CommRing R]

def energy (d : I → R → R) (Γ : I → I → I → R) (u : I → R) (e p : R) :=
  der d u e + (e+p) * expansion d Γ u

def euler (d : I → R → R) (Γ : I → I → I → R) (g : I → I → R) (u : I → R)
    (e p : R) (j : I) :=
  (e+p) * lower g (nabla d Γ u u) j + d j p + der d u p * lower g u j

variable {d : I → R → R} {Γ : I → I → I → R} {g h : I → I → R} {half : R} {u : I → R}

theorem euler_orthogonal (hd : Partial d) (co : Compatible d g Γ)
    (sym : ∀ i j, g i j = g j i) (two : half + half = 1)
    (unit : gram g u u = -1) (e p : R) : form (euler d Γ g u e p) u = 0 := by
  have z := orthogonal hd co sym two unit u
  have eq : form (euler d Γ g u e p) u =
      (e+p) * gram g u (nabla d Γ u u) + der d u p + der d u p * gram g u u := by
    rw [contraction,contraction]
    simp only [form,euler,mul_add,mul_left_comm (e+p),mul_left_comm (der d u p),
      Finset.sum_add_distrib,Finset.mul_sum]
    rfl
  rw [eq,unit,z]
  ring

variable [DecidableEq I]

theorem div_split (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (u : I → R) (e p : R) (j : I) :
    div d Γ h (stress g u e p) j =
      energy d Γ u e p * lower g u j + euler d Γ g u e p j :=
  div_stress m hd co u e p j

theorem div_along (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (two : half + half = 1) (unit : gram g u u = -1) (e p : R) :
    form (div d Γ h (stress g u e p)) u = -energy d Γ u e p := by
  have he : form (div d Γ h (stress g u e p)) u =
      energy d Γ u e p * gram g u u + form (euler d Γ g u e p) u := by
    rw [contraction]
    simp only [form,div_split m hd co,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,mul_left_comm (energy d Γ u e p)]
  rw [he,euler_orthogonal hd co m.symm two unit,unit,mul_neg_one,add_zero]

theorem balance_iff (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (two : half + half = 1) (unit : gram g u u = -1) (e p : R) :
    (∀ j, div d Γ h (stress g u e p) j = 0) ↔
      energy d Γ u e p = 0 ∧ ∀ j, euler d Γ g u e p j = 0 := by
  constructor
  · intro c
    have b := div_along m hd co two unit e p
    simp only [form,c,mul_zero,Finset.sum_const_zero,eq_neg_iff_add_eq_zero,zero_add] at b
    refine ⟨b,fun j => ?_⟩
    simpa only [div_split m hd co,b,zero_mul,zero_add] using c j
  · rintro ⟨b,l⟩ j
    rw [div_split m hd co,b,l,zero_mul,zero_add]

theorem dust_iff (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (two : half + half = 1) (unit : gram g u u = -1) {e : R} (he : IsUnit e) :
    (∀ j, div d Γ h (stress g u e 0) j = 0) ↔
      energy d Γ u e 0 = 0 ∧ nabla d Γ u u = 0 := by
  rw [balance_iff m hd co two unit]
  apply and_congr_right
  intro _
  have a (j : I) : euler d Γ g u e 0 j = e * lower g (nabla d Γ u u) j := by
    simp [euler,der,hd.zero]
  simp only [a,he.mul_right_eq_zero]
  constructor
  · intro b
    funext i
    have eq := raise_lower m (nabla d Γ u u) i
    change (∑ j, h i j * lower g (nabla d Γ u u) j) = _ at eq
    simpa only [Pi.zero_apply,b,mul_zero,Finset.sum_const_zero] using eq.symm
  · intro b j
    simp [b,lower]

end GR.Flow
