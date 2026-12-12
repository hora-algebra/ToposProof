import GR.Palatini
import GR.Density

/-! First variation of the local Einstein--Hilbert density, with its exact
divergence term retained. There is no integration or boundary hypothesis. -/

namespace GR.Variation
variable {A I : Type*} [CommRing A] [Fintype I]
variable {d : I → A → A} {D : A → A} {Γ : I → I → I → A}
variable {g h : I → I → A} {half Λ ρ : A}

/-- The local Einstein--Hilbert Lagrangian with cosmological term. -/
def hilbert (d : I → A → A) (Γ : I → I → I → A) (h : I → I → A) (Λ ρ : A) : A :=
  ρ * (trace h (ricci (curvature d Γ)) - (Λ + Λ))

/-- Components of the variation of the inverse metric. -/
def delta (D : A → A) (h : I → I → A) (i j : I) := D (h i j)

theorem trace_rule (v : Variation d D) (h t : I → I → A) :
    D (trace h t) = trace (delta D h) t + trace h (delta D t) := by
  simp only [trace, delta, v.sum, v.mul, Finset.sum_add_distrib]

theorem trace_op (x g h r : I → I → A) (half Λ : A) :
    trace x (einstein g h r half Λ) =
      trace x r + (Λ - half * trace h r) * trace x g := by
  simp only [einstein, trace, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Covariant divergence of a contravariant vector. -/
def divergence (d : I → A → A) (Γ : I → I → I → A) (P : I → A) : A :=
  ∑ a, (d a (P a) + ∑ c, Γ a a c * P c)

theorem divergence_density (hd : Partial d)
    (volume : ∀ i, d i ρ = ρ * ∑ a, Γ a a i) (P : I → A) :
    ρ * divergence d Γ P = ∑ a, d a (ρ * P a) := by
  simp only [divergence, hd.mul, volume, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun a c => ρ * (Γ c c a * P a)), add_comm]

variable [DecidableEq I]

/-- Boundary vector of the metric variation. -/
def flux (D : A → A) (Γ : I → I → I → A) (h : I → I → A) (a : I) : A :=
  trace h (adjust (fun a i j => D (Γ a i j)) a)

theorem flux_formula (D : A → A) (Γ : I → I → I → A) (h : I → I → A) (a : I) :
    flux D Γ h a = (∑ b, ∑ j, h b j * D (Γ a j b)) -
      ∑ b, h b a * (∑ c, D (Γ c c b)) := by
  simp [flux, trace, adjust, contraction, mul_sub, Finset.sum_sub_distrib, mul_ite]

/-- Contracted Palatini identity. -/
theorem contracted (v : Variation d D) (m : Metric g h) (hd : Partial d)
    (ht : TorsionFree Γ) (co : Compatible d g Γ) :
    trace h (delta D (ricci (curvature d Γ))) = divergence d Γ (flux D Γ h) := by
  let S := adjust (fun a i j => D (Γ a i j))
  have entry (a b j : I) :
      h b j * (cov2 d Γ (S a) a b j + ∑ c, Γ a a c * S c b j) =
      h b j * cov2 d Γ (S a) a b j + ∑ c, Γ a a c * (h b j * S c b j) := by
    simp only [mul_add, Finset.mul_sum]
    exact congrArg (_ + ·) <| Finset.sum_congr rfl fun _ _ => by ring
  let f := fun a b j => h b j * (cov2 d Γ (S a) a b j + ∑ c, Γ a a c * S c b j)
  calc
    _ = ∑ b, ∑ j, ∑ a, f a b j := by
      simp only [trace, delta, ricci_variation v hd ht, Finset.mul_sum, f, S]
    _ = ∑ a, ∑ b, ∑ j, f a b j := by
      rw [Finset.sum_comm (f := fun a b => ∑ j, f a b j)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      change _ = d a (trace h (S a)) + ∑ c, Γ a a c * trace h (S c)
      rw [d_trace m hd co]
      simp only [f, entry, trace, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm (f := fun c b => ∑ j, Γ a a c * (h b j * S c b j))]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem hilbert_variation (v : Variation d D) (m : Metric g h) (hd : Partial d)
    (ht : TorsionFree Γ) (co : Compatible d g Γ)
    (two : half + half = 1) (cosmo : D Λ = 0)
    (density : D ρ = -half * ρ * trace (delta D h) g)
    (volume : ∀ i, d i ρ = ρ * ∑ a, Γ a a i) :
    D (hilbert d Γ h Λ ρ) =
      ρ * trace (delta D h) (einstein g h (ricci (curvature d Γ)) half Λ) +
      ∑ a, d a (ρ * flux D Γ h a) := by
  rw [hilbert, v.mul, density, v.sub, v.add Λ, cosmo, trace_rule v,
    contracted v m hd ht co, ← divergence_density hd volume, trace_op]
  generalize trace (delta D h) g = t
  calc
    _ = ρ * (trace (delta D h) (ricci (curvature d Γ)) +
        ((half + half) * Λ - half * trace h (ricci (curvature d Γ))) * t)
        + ρ * divergence d Γ (flux D Γ h) := by ring
    _ = _ := by rw [two, one_mul]


/-- Local Einstein--Hilbert first variation for a parameter derivative
commuting with the coordinate derivatives. The unit density is a chosen
square root of minus the determinant. No density derivatives are assumed. -/
theorem first_variation (v : Variation d D) (m : Metric g h) (hd : Partial d)
    (ht : TorsionFree Γ) (co : Compatible d g Γ)
    (two : half + half = 1) (cosmo : D Λ = 0)
    (unit : IsUnit ρ) (det : ρ^2 = -(Matrix.of g).det) :
    D (hilbert d Γ h Λ ρ) =
      ρ * trace (delta D h) (einstein g h (ricci (curvature d Γ)) half Λ) +
      ∑ a, d a (ρ * flux D Γ h a) := by
  apply hilbert_variation v m hd ht co two cosmo
    (density_variation m D v.add v.mul half ρ two unit det)
  intro i
  rw [density_partial m hd co half ρ two unit det i]
  simp only [ht _ i _]

end GR.Variation
