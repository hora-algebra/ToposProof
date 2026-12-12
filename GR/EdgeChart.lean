import GR.MicroConnection

/-! Transport commutes with differential changes of coordinates. The source
frame is evaluated at the start, the target frame at the shifted endpoint.
In particular all parametrized geodesics transform as expected. -/

namespace GR.Curve

variable {A B C I : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Fintype I] {d : I → A → A} {D : I → B → B}
  {f : A →+* B} {J K : I → I → B} {Γ : I → I → I → A} {L : I → I → I → B}
  (p : Curve D C)

def frame (J : I → I → B) (w : I → C) (a : I) : C :=
  ∑ b, p.pull (J a b) * w b

variable [DecidableEq I] (ch : Chart d D f J K)
include ch in
theorem frame_inverse (w : I → C) : p.frame K (p.frame J w) = w := by
  funext a
  simp only [frame, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, ch.kj, apply_ite p.pull, map_one, map_zero]
  simp

def through (ch : Chart d D f J K) : Curve d C where
  pull := p.pull.comp f
  dt := p.dt
  prod := p.prod
  v := p.frame J p.v
  chain x := by
    simp only [RingHom.comp_apply, p.chain, ch.chain, map_sum, map_mul,
      frame, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

private theorem coeff_frame (tr : Transforms D f J Γ L) (a b : I) :
    ∑ l, p.pull (J a l) * p.coeff L l b =
      p.dt (p.pull (J a b)) + ∑ k, (p.through ch).coeff Γ a k * p.pull (J k b) := by
  have e : (∑ l, p.pull (J a l) * p.coeff L l b) =
      ∑ i, p.pull (∑ l, J a l * L l i b) * p.v i := by
    simp only [coeff, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
  rw [e, p.chain]
  simp only [tr a _ b, map_add, map_sum, map_mul, Finset.sum_mul, add_mul,
    Finset.sum_add_distrib, coeff, through, frame, RingHom.comp_apply, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem frame_term (tr : Transforms D f J Γ L) (w : I → C) (a : I) : (∑ l, p.pull (J a l) * ∑ b, p.coeff L l b * w b) =
      (∑ b, p.dt (p.pull (J a b)) * w b) +
      ∑ k, (p.through ch).coeff Γ a k * ∑ b, p.pull (J k b) * w b := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, coeff_frame p ch tr, add_mul, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]

theorem along_frame (tr : Transforms D f J Γ L) (w : I → C) :
    p.frame J (p.along L w) = (p.through ch).along Γ (p.frame J w) := by
  funext a
  change (∑ l, p.pull (J a l) * (p.dt (w l) + ∑ b, p.coeff L l b * w b)) =
    p.dt (p.frame J w a) + ∑ k, (p.through ch).coeff Γ a k * p.frame J w k
  simp only [frame, mul_add, Finset.sum_add_distrib, frame_term p ch tr, map_sum, p.prod]
  ring

theorem back_frame (tr : Transforms D f J Γ L) (t : C) (w : I → C) :
    p.frame J (p.back L t w) = (p.through ch).back Γ t (p.frame J w) := by
  funext a
  rw [back, ← along_frame p ch tr]
  simp only [frame, back, mul_add, Finset.sum_add_distrib,
    mul_left_comm (p.pull (J _ _)) t, ← Finset.mul_sum]

/-- The Jacobian in the endpoint slot must move with the curve. -/
theorem edge_frame (tr : Transforms D f J Γ L) {t : C} (ht : t * t = 0) (w : I → C) :
    p.frame J (p.edge L t w) =
      (p.through ch).edge Γ t (fun a => ∑ b, p.shift t ht (p.pull (J a b)) * w b) := by
  have eq (a : I) : (∑ b, p.shift t ht (p.pull (J a b)) * w b) =
      p.frame J w a + t * ∑ b, p.dt (p.pull (J a b)) * w b := by
    change (∑ b, (p.pull (J a b) + t * p.dt (p.pull (J a b))) * w b) = _
    simp only [frame, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  funext a
  change (∑ l, p.pull (J a l) * (w l + t * ∑ b, p.coeff L l b * w b)) = _
  simp only [eq, edge, mul_add, Finset.sum_add_distrib, mul_left_comm (p.pull (J _ _)) t,
    mul_left_comm ((p.through ch).coeff Γ _ _) t, ← Finset.mul_sum, frame_term p ch tr]
  rw [← mul_assoc t t, ht]
  unfold frame
  ring

theorem geodesic_frame (tr : Transforms D f J Γ L) :
    p.Geodesic L ↔ (p.through ch).Geodesic Γ := by
  have e : p.frame J (p.acceleration L) = (p.through ch).acceleration Γ := by
    rw [← along_self, ← along_self, p.along_frame ch tr]
    rfl
  constructor
  · intro g a
    rw [← e]
    simp [frame, g _]
  · intro g a
    rw [← p.frame_inverse ch (p.acceleration L), e]
    simp [frame, g _]

end GR.Curve
