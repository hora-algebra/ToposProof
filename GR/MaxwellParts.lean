import GR.FieldKinetic

/-!
# Integration by parts for the Maxwell variation, before integration

Contract the field with a variation vector v and raise the remaining
index. Its divergence consists of the term differentiating v and the
Maxwell current paired with v. A compatible density converts this to
a sum of coordinate derivatives.
-/
namespace GR.Variation
open GR.PerfectPairing
variable {I A : Type*} [Fintype I] [CommRing A] {d : I → A → A}
  {Γ : I → I → I → A} {g h : I → I → A} {κ half ρ : A}

theorem derivative_insertion (hd : Partial d) (Γ : I → I → I → A)
    (F : I → I → A) (v : I → A) (i j : I) :
    Flow.covector d Γ (lower F v) i j =
      lower (cov2 d Γ F i) v j + lower F (Connection.nabla d Γ i v) j := by
  have e : (∑ b, ∑ a, Γ a i j * F a b * v b) =
      ∑ a, ∑ b, Γ a i j * (F a b * v b) := by
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have k : (∑ b, ∑ a, Γ a i b * F j a * v b) =
      ∑ a, ∑ b, F j a * (Γ a i b * v b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [Flow.covector,cov2,Connection.nabla,lower,hd.sum,hd.mul,sub_mul,add_mul,mul_add,
    Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,e,k]
  ring

theorem trace_insertion (d : I → A → A) (Γ : I → I → I → A)
    (h F : I → I → A) (v : I → A) :
    (∑ i, ∑ j, h i j * lower (cov2 d Γ F i) v j) = form (div d Γ h F) v := by
  simp only [form,lower,div,Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq I]

theorem divergence_lower (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ) (u : I → A) :
    divergence d Γ u = ∑ i, ∑ j, h i j * Flow.covector d Γ (lower g u) i j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Flow.nabla_lower hd co]
  exact (raise_lower m (Connection.nabla d Γ i u) i).symm

theorem divergence_insertion (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (F : I → I → A) (v : I → A) :
    divergence d Γ (lower h (lower F v)) =
      form (div d Γ h F) v + work d Γ h F v := by
  have e : lower g (lower h (lower F v)) = lower F v := funext (lower_raise m _)
  rw [divergence_lower m hd co,e]
  simp only [derivative_insertion hd,mul_add,Finset.sum_add_distrib,trace_insertion,work]

def potentialFlux (h F : I → I → A) (κ ρ : A) (v : I → A) (i : I) :=
  (κ + κ) * ρ * lower h (lower F v) i

theorem by_parts (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (tf : TorsionFree Γ) (two : half + half = 1) (det : ρ^2 = -(Matrix.of g).det)
    (ck : ∀ i, d i κ = 0) (F : I → I → A) (v : I → A) :
    (κ + κ) * ρ * work d Γ h F v =
      (∑ i, d i (potentialFlux h F κ ρ v i)) -
        (κ + κ) * ρ * form (div d Γ h F) v := by
  have r (i : I) : d i ((κ+κ)*ρ) = (κ+κ)*ρ * ∑ a, Γ a a i := by
    rw [hd.mul,hd.add,ck,zero_add,zero_mul,zero_add,
      density_partial m hd co half ρ two (density_unit m det) det]
    simp only [tf _ i _,mul_assoc]
  have k := divergence_density hd r (lower h (lower F v))
  rw [divergence_insertion m hd co,mul_add] at k
  exact (eq_sub_of_add_eq ((add_comm _ _).trans k))

end GR.Variation
