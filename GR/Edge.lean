import GR.Deviation

/-!
# Parallel transport over an infinitesimal edge

On a parameter algebra B the endpoint of an edge is read by the ring
homomorphism 1 + t ∂. A section is first evaluated there, then transported
back to the starting point by the inverse of 1 - t Γ(v). These formulas
work for a curve into any coordinate patch. Only the inverse law for the
operator on sections requires the parameter t to be stationary.
-/

namespace GR.Curve

variable {A I B : Type*} [CommRing A] [CommRing B] [Fintype I]
variable {d : I → A → A} (p : Curve d B) (Γ : I → I → I → A)

theorem dt_one : p.dt 1 = 0 := by
  have h := p.prod 1 1
  rw [one_mul, one_mul, mul_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Translate scalar arguments to the endpoint. -/
def shift (t : B) (ht : t * t = 0) : B →+* B where
  toFun x := x + t * p.dt x
  map_zero' := by simp
  map_one' := by simp [dt_one]
  map_add' x y := by rw [map_add]; ring
  map_mul' x y := by
    rw [p.prod]
    calc
      _ = (x + t * p.dt x) * (y + t * p.dt y) - t * t * (p.dt x * p.dt y) := by ring
      _ = _ := by rw [ht, zero_mul, sub_zero]

/-- Pull an endpoint vector back along the edge. Use -t for forward transport. -/
def edge (t : B) (w : I → B) (a : I) : B :=
  w a + t * ∑ b, p.coeff Γ a b * w b

theorem edge_cancel {t : B} (ht : t * t = 0) (w : I → B) :
    p.edge Γ t (p.edge Γ (-t) w) = w := by
  funext a
  simp only [edge, mul_add, Finset.sum_add_distrib,
    mul_left_comm (p.coeff Γ _ _) (-t), ← Finset.mul_sum]
  rw [← mul_assoc t (-t), mul_neg, ht]
  ring

/-- Covariant shift of a section. -/
def back (t : B) (w : I → B) (a : I) : B :=
  w a + t * p.along Γ w a

theorem back_edge {t : B} (ht : t * t = 0) (w : I → B) :
    p.back Γ t w = p.edge Γ t (fun b => p.shift t ht (w b)) := by
  funext a
  change w a + t * (p.dt (w a) + ∑ b, p.coeff Γ a b * w b) =
    w a + t * p.dt (w a) + t * ∑ b, p.coeff Γ a b * (w b + t * p.dt (w b))
  simp only [mul_add, Finset.sum_add_distrib,
    mul_left_comm (p.coeff Γ _ _) t, ← Finset.mul_sum]
  ring_nf
  simp [sq, ht]

theorem along_affine (w u : I → B) (t : B) (a : I) :
    p.along Γ (fun b => w b + t * u b) a =
      p.along Γ w a + p.dt t * u a + t * p.along Γ u a := by
  simp only [along, map_add, p.prod, mul_add, Finset.sum_add_distrib,
    mul_left_comm (p.coeff Γ _ _) t, ← Finset.mul_sum]
  ring

theorem along_back (q : Curve d B) (w : I → B) {t : B} (h : p.dt t = 0) (a : I) :
    p.along Γ (q.back Γ t w) a = p.along Γ w a + t * p.along Γ (q.along Γ w) a := by
  unfold back
  rw [along_affine, h, zero_mul, add_zero]

theorem back_cancel {t : B} (ht : t * t = 0) (h : p.dt t = 0) (w : I → B) :
    p.back Γ t (p.back Γ (-t) w) = w := by
  funext a
  have hm : p.dt (-t) = 0 := by rw [map_neg, h, neg_zero]
  change p.back Γ (-t) w a + t * p.along Γ (p.back Γ (-t) w) a = w a
  rw [along_back p Γ p w hm, mul_add, ← mul_assoc t (-t), mul_neg, ht]
  unfold back
  ring

theorem back_semilinear {t : B} (ht : t * t = 0) (f : B) (w : I → B) (a : I) :
    p.back Γ t (fun b => f * w b) a = p.shift t ht f * p.back Γ t w a := by
  rw [back_edge p Γ ht, back_edge p Γ ht]
  simp only [edge, map_mul, mul_left_comm (p.coeff Γ _ _) (p.shift t ht f), ← Finset.mul_sum]
  ring

theorem shift_cancel {t : B} (ht : t * t = 0) (h : p.dt t = 0) (x : B) :
    p.shift t ht (p.shift (-t) (by rw [neg_mul_neg, ht]) x) = x := by
  change x + -t * p.dt x + t * p.dt (x + -t * p.dt x) = x
  rw [map_add, p.prod, map_neg, h, neg_zero, zero_mul, zero_add, mul_add,
    ← mul_assoc t (-t), mul_neg, ht]
  ring

theorem shift_comm {q : Curve d B} (s : Surface p q) {t u : B}
    (ht : t * t = 0) (hu : u * u = 0) (pt : p.dt u = 0) (qt : q.dt t = 0) (x : B) :
    p.shift t ht (q.shift u hu x) = q.shift u hu (p.shift t ht x) := by
  change x + u * q.dt x + t * p.dt (x + u * q.dt x) =
    x + t * p.dt x + u * q.dt (x + t * p.dt x)
  rw [map_add, map_add, p.prod, q.prod, pt, qt, s.comm]
  ring

theorem geodesic_back (g : p.Geodesic Γ) (t : B) :
    p.back Γ t p.v = p.v := by
  funext a
  rw [back, along_self, g a, mul_zero, add_zero]

end GR.Curve
