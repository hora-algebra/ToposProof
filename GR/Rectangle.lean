import GR.Edge

/-!
# Curvature from the four sides of a micro-square

For scalars the two translations commute and the loop is the identity.
For vectors we use the same translations with parallel transport back
to the source (see `back_edge`). The product is written in pullback
order. With this orientation the coefficient is +R(p,q).
-/

namespace GR.Curve

variable {A I B : Type*} [CommRing A] [CommRing B] [Fintype I]
variable {d : I → A → A} (p q : Curve d B) (Γ : I → I → I → A)

/-- A micro-square with constant square-zero side parameters.
Their product need not vanish. -/
structure Square (t u : B) : Prop extends Surface p q where
  tt : t * t = 0
  uu : u * u = 0
  pt : p.dt t = 0
  pu : p.dt u = 0
  qt : q.dt t = 0
  qu : q.dt u = 0

def circuit (t u : B) (w : I → B) : I → B :=
  p.back Γ t (q.back Γ u (p.back Γ (-t) (q.back Γ (-u) w)))

variable {p q} {t u : B}

theorem Square.closes (s : Square p q t u) (x : B) :
    p.shift t s.tt (q.shift u s.uu (p.shift (-t) (by rw [neg_mul_neg, s.tt])
      (q.shift (-u) (by rw [neg_mul_neg, s.uu]) x))) = x := by
  rw [shift_comm p s.toSurface s.tt s.uu s.pu s.qt, shift_cancel p s.tt s.pt,
    shift_cancel q s.uu s.qu]

theorem two_routes (s : Square p q t u) (w : I → B) (a : I) :
    p.back Γ t (q.back Γ u w) a - q.back Γ u (p.back Γ t w) a =
      t * u * ∑ b, (∑ i, ∑ j, p.pull (curvature d Γ a b i j) * p.v i * q.v j) * w b := by
  change (q.back Γ u w a + t * p.along Γ (q.back Γ u w) a) -
    (p.back Γ t w a + u * q.along Γ (p.back Γ t w) a) = _
  rw [along_back p Γ q w s.pu, along_back q Γ p w s.qt,
    ← along_commutator Γ s.toSurface]
  unfold back
  ring

private theorem mixed_back (s : Square p q t u) (w : I → B) (b : I) :
    t * u * p.back Γ (-t) (q.back Γ (-u) w) b = t * u * w b := by
  change t * u * ((w b + -u * q.along Γ w b) +
      -t * p.along Γ (q.back Γ (-u) w) b) = _
  rw [mul_add, mul_add, ← mul_assoc _ (-u), ← mul_assoc _ (-t),
    mul_neg, mul_neg, mul_assoc t u u, s.uu, mul_right_comm t u t, s.tt]
  ring

/-- A holonomy formula for arbitrary surfaces, including curved coordinate
images of rectangles. No torsion or metric hypothesis is needed. -/
theorem holonomy (s : Square p q t u) (w : I → B) (a : I) :
    p.circuit q Γ t u w a = w a +
      t * u * ∑ b, (∑ i, ∑ j, p.pull (curvature d Γ a b i j) * p.v i * q.v j) * w b := by
  have h := two_routes Γ s (p.back Γ (-t) (q.back Γ (-u) w)) a
  rw [back_cancel p Γ s.tt s.pt, back_cancel q Γ s.uu s.qu] at h
  unfold circuit
  rw [← sub_eq_iff_eq_add', h, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [mul_left_comm (t*u), mixed_back Γ s, mul_left_comm (t*u)]

/-- At zero curvature, the circuit fixes every section. -/
theorem flat_circuit (s : Square p q t u) (flat : ∀ a b i j, curvature d Γ a b i j = 0)
    (w : I → B) : p.circuit q Γ t u w = w := by
  funext a
  simp [holonomy Γ s, flat]

end GR.Curve
