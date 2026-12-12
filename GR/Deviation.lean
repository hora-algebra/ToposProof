import GR.Geodesic

/-!
Two directions on the same parameter algebra. The mixed-velocity equation
is automatic if components are obtained by applying the two commuting
derivations to a common tuple of coordinates.
-/
namespace GR.Curve

variable {A : Type*} {I : Type*} [CommRing A] [Fintype I] {B : Type*} [CommRing B]
variable {d : I → A → A} (p q : Curve d B) (Γ : I → I → I → A)

/-- The two pullbacks describe the same map of coordinates. -/
structure Surface : Prop where
  same : p.pull = q.pull
  comm : ∀ f, p.dt (q.dt f) = q.dt (p.dt f)
  mixed : ∀ i, p.dt (q.v i) = q.dt (p.v i)

theorem surface_of_coordinates (same : p.pull = q.pull)
    (comm : ∀ f, p.dt (q.dt f) = q.dt (p.dt f)) (x : I → B)
    (hp : ∀ i, p.v i = p.dt (x i)) (hq : ∀ i, q.v i = q.dt (x i)) :
    Surface p q := by
  refine ⟨same, comm, fun i ↦ ?_⟩
  rw [hp, hq, comm]

def coeff (a b : I) : B := ∑ i, p.pull (Γ a i b) * p.v i

def along (w : I → B) (a : I) : B :=
  p.dt (w a) + ∑ b, p.coeff Γ a b * w b

theorem along_components (w : I → B) (a : I) :
    p.along Γ w a = p.dt (w a) + ∑ i, ∑ j, p.pull (Γ a i j) * p.v i * w j := by
  unfold along coeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem along_self : p.along Γ p.v = p.acceleration Γ := by
  funext a
  exact p.along_components Γ p.v a

variable {p q Γ}

theorem along_velocity (s : Surface p q) (tf : TorsionFree Γ) :
    p.along Γ q.v = q.along Γ p.v := by
  funext a
  rw [along_components, along_components, s.mixed, s.same, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tf a i j]
  ring

private theorem coeff_prod (Γ : I → I → I → A) (same : p.pull = q.pull) (a b : I) :
    (∑ c, p.coeff Γ a c * q.coeff Γ c b) =
    ∑ i, ∑ j, p.pull (∑ c, Γ a i c * Γ c j b) * p.v i * q.v j := by
  unfold coeff
  simp only [same, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
  conv => lhs; arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

private theorem coeff_deriv (Γ : I → I → I → A) (same : p.pull = q.pull) (a b : I) :
    p.dt (q.coeff Γ a b) =
    (∑ i, ∑ j, p.pull (d i (Γ a j b)) * p.v i * q.v j) +
      ∑ j, p.pull (Γ a j b) * p.dt (q.v j) := by
  unfold coeff
  simp only [← same, map_sum, p.prod, p.chain, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ p.pull (d i (Γ a j b)) * p.v i * q.v j)]

theorem curvature_pullback (Γ : I → I → I → A) (s : Surface p q) (a b : I) :
    p.dt (q.coeff Γ a b) - q.dt (p.coeff Γ a b) +
      ∑ c, (p.coeff Γ a c * q.coeff Γ c b - q.coeff Γ a c * p.coeff Γ c b) =
    ∑ i, ∑ j, p.pull (curvature d Γ a b i j) * p.v i * q.v j := by
  rw [Finset.sum_sub_distrib, coeff_prod Γ s.same, coeff_prod Γ s.same.symm,
    coeff_deriv Γ s.same, coeff_deriv Γ s.same.symm]
  simp only [s.mixed, ← s.same, curvature, Finset.sum_sub_distrib, map_add, map_sub,
    add_mul, sub_mul, Finset.sum_add_distrib]
  have swap (f : I → I → A) :
      (∑ i, ∑ j, p.pull (f i j) * q.v i * p.v j) =
      ∑ i, ∑ j, p.pull (f j i) * p.v i * q.v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [swap (fun i j ↦ d i (Γ a j b)), swap (fun i j ↦ ∑ c, Γ a i c * Γ c j b)]
  ring

private theorem along_along (p q : Curve d B) (Γ : I → I → I → A) (w : I → B) (a : I) :
    p.along Γ (q.along Γ w) a =
      p.dt (q.dt (w a)) +
      (∑ b, p.dt (q.coeff Γ a b) * w b) +
      (∑ b, q.coeff Γ a b * p.dt (w b)) +
      (∑ b, p.coeff Γ a b * q.dt (w b)) +
      ∑ b, (∑ c, p.coeff Γ a c * q.coeff Γ c b) * w b := by
  unfold along
  simp only [map_add, map_sum, p.prod, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
    Finset.sum_mul, ← mul_assoc]
  rw [Finset.sum_comm]
  ring

theorem along_commutator (Γ : I → I → I → A) (s : Surface p q) (w : I → B) (a : I) :
    p.along Γ (q.along Γ w) a - q.along Γ (p.along Γ w) a =
      ∑ b, (∑ i, ∑ j, p.pull (curvature d Γ a b i j) * p.v i * q.v j) * w b := by
  rw [along_along, along_along, s.comm]
  simp_rw [← curvature_pullback Γ s, Finset.sum_sub_distrib, add_mul,
    sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem geodesic_deviation (s : Surface p q) (tf : TorsionFree Γ) (geo : p.Geodesic Γ) (a : I) :
    p.along Γ (p.along Γ q.v) a =
      ∑ b, (∑ i, ∑ j, p.pull (curvature d Γ a b i j) * p.v i * q.v j) * p.v b := by
  rw [along_velocity s tf, ← along_commutator Γ s, along_self]
  have zero : q.along Γ (p.acceleration Γ) a = 0 := by
    simp [along, geo _]
  rw [zero, sub_zero]

end GR.Curve
