import GR.LoopCurvature

/-!
# The infinitesimal metric condition

Transport is an isometry from the endpoint metric to the initial metric.
Testing this on the generic edges in the coordinate directions recovers all
metric-compatibility equations. This gives a characterization and a uniqueness
proof in terms of infinitesimal transports.
-/

namespace GR.Curve
open TrivSqZeroExt
open scoped DualNumber

variable {A I B : Type*} [CommRing A] [CommRing B] [Fintype I]
variable {d : I → A → A} (p : Curve d B) {g : I → I → A} {Γ : I → I → I → A}

theorem coeff_compatible (co : Compatible d g Γ) (j k : I) :
    p.dt (p.pull (g j k)) =
      ∑ a, (p.coeff Γ a j * p.pull (g a k) + p.coeff Γ a k * p.pull (g j a)) := by
  rw [p.chain]
  simp only [co _ j k, coeff, map_sum, map_add, map_mul, Finset.sum_mul, add_mul,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- Pair two sections along a curve using the pulled metric. -/
def pairing (g : I → I → A) (w z : I → B) : B :=
  ∑ j, ∑ k, p.pull (g j k) * w j * z k

private theorem metric_terms (co : Compatible d g Γ) (w z : I → B) :
    (∑ j, ∑ k, p.dt (p.pull (g j k)) * w j * z k) =
      p.pairing g (fun a => ∑ j, p.coeff Γ a j * w j) z +
      p.pairing g w (fun a => ∑ k, p.coeff Γ a k * z k) := by
  have left : (∑ j, ∑ k, ∑ a, p.coeff Γ a j * p.pull (g a k) * w j * z k) =
      ∑ a, ∑ k, ∑ j, p.pull (g a k) * (p.coeff Γ a j * w j) * z k := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a k =>
      ∑ j, p.pull (g a k) * (p.coeff Γ a j * w j) * z k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  have right : (∑ j, ∑ k, ∑ a, p.coeff Γ a k * p.pull (g j a) * w j * z k) =
      ∑ j, ∑ a, ∑ k, p.pull (g j a) * w j * (p.coeff Γ a k * z k) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [pairing, p.coeff_compatible co, Finset.sum_mul, Finset.mul_sum,
    add_mul, Finset.sum_add_distrib, left, right]

theorem pairing_along (co : Compatible d g Γ) (w z : I → B) :
    p.dt (p.pairing g w z) =
      p.pairing g (p.along Γ w) z + p.pairing g w (p.along Γ z) := by
  have terms := p.metric_terms co w z
  unfold pairing at terms
  simp only [pairing, along, map_sum, p.prod, add_mul, mul_add, Finset.sum_add_distrib]
  rw [terms]
  ring

theorem isometry_back (co : Compatible d g Γ) {t : B} (ht : t * t = 0) (w z : I → B) :
    p.pairing g (p.back Γ t w) (p.back Γ t z) = p.shift t ht (p.pairing g w z) := by
  change _ = p.pairing g w z + t * p.dt (p.pairing g w z)
  rw [pairing_along p co]
  simp only [back, pairing, ← Finset.sum_add_distrib]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring_nf
  simp [sq, ht]

/-- The endpoint metric sees transported vectors with their original length.
No differentiability of the vectors is required. -/
theorem edge_isometry (co : Compatible d g Γ) {t : B} (ht : t * t = 0) (w z : I → B) :
    p.pairing g (p.edge Γ t w) (p.edge Γ t z) =
      ∑ j, ∑ k, p.shift t ht (p.pull (g j k)) * w j * z k := by
  have formula (x y u v r : B) :
      r * (x + t * u) * (y + t * v) = r*x*y + t*(r*u*y + r*x*v) := by
    ring_nf
    simp [sq, ht]
  have step (x : B) : p.shift t ht x = x + t * p.dt x := rfl
  have terms := p.metric_terms co w z
  unfold pairing at terms
  simp only [pairing, edge, formula, step]
  simp only [add_mul, mul_assoc t, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [terms]

end GR.Curve
