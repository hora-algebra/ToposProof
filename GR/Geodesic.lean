import GR.Koszul
import GR.Derivative

/-!
The algebra of parameters B need not equal the coordinate algebra A.
The chain rule specifies how velocity acts on all pulled back scalars.
-/
namespace GR

variable {A : Type*} {I : Type*} [CommRing A] [Fintype I]

structure Curve (d : I → A → A) (B : Type*) [CommRing B] where
  pull : A →+* B
  dt : B →+ B
  prod : ∀ x y, dt (x * y) = dt x * y + x * dt y
  v : I → B
  chain : ∀ f, dt (pull f) = ∑ i, pull (d i f) * v i

namespace Curve
variable {B : Type*} [CommRing B] {d : I → A → A}
variable (p : Curve d B) (g : I → I → A) (Γ : I → I → I → A)

/-- Covariant acceleration for an affine parameter. -/
def acceleration (a : I) : B :=
  p.dt (p.v a) + ∑ i, ∑ j, p.pull (Γ a i j) * p.v i * p.v j

def Geodesic : Prop := ∀ a, p.acceleration Γ a = 0

def lower (w : I → B) (k : I) : B := ∑ j, p.pull (g k j) * w j

def speedSq : B := ∑ i, ∑ j, p.pull (g i j) * p.v i * p.v j

def lagrangian (half : A) : B := p.pull half * p.speedSq g

def momentum : I → B := p.lower g p.v

def force (half : A) (k : I) : B :=
  p.pull half * (∑ i, ∑ j, p.pull (d k (g i j)) * p.v i * p.v j)

def EulerLagrange (half : A) : Prop :=
  ∀ k, p.dt (p.momentum g k) = p.force g half k

variable {g Γ} {h : I → I → A} {half : A}

theorem pull_two (two : half + half = 1) : p.pull half + p.pull half = 1 := by
  rw [← map_add, two, map_one]

theorem pull_metric [DecidableEq I] (m : Metric g h) :
    Metric (fun i j ↦ p.pull (g i j)) (fun i j ↦ p.pull (h i j)) := by
  refine ⟨fun i j ↦ congrArg p.pull (m.symm i j), fun i j ↦ congrArg p.pull (m.invSymm i j), ?_⟩
  intro i j
  simpa only [map_sum, map_mul, apply_ite p.pull, map_one, map_zero] using congrArg p.pull (m.inv i j)

theorem lower_acceleration (k : I) :
    p.lower g (p.acceleration Γ) k =
    (∑ j, p.pull (g k j) * p.dt (p.v j)) +
    ∑ i, ∑ j, p.pull (firstKind g Γ i j k) * p.v i * p.v j := by
  unfold lower acceleration firstKind
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, map_sum,
    Finset.sum_mul, map_mul, ← mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem momentum_derivative (k : I) :
    p.dt (p.momentum g k) =
    (∑ j, p.pull (g k j) * p.dt (p.v j)) +
    ∑ i, ∑ j, p.pull (d i (g k j)) * p.v i * p.v j := by
  unfold momentum lower
  simp only [map_sum, p.prod, p.chain, Finset.sum_mul, Finset.sum_add_distrib]
  rw [add_comm, Finset.sum_comm (f := fun j i ↦ p.pull (d i (g k j)) * p.v i * p.v j)]

theorem quadratic_swap (f : I → I → B) :
    (∑ i, ∑ j, f j i * p.v i * p.v j) = ∑ i, ∑ j, f i j * p.v i * p.v j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem d_momentum [DecidableEq I] (m : Metric g h) (two : half + half = 1)
    (tf : TorsionFree Γ) (co : Compatible d g Γ) (k : I) :
    p.dt (p.momentum g k) = p.lower g (p.acceleration Γ) k + p.force g half k := by
  rw [momentum_derivative, lower_acceleration, add_assoc]
  congr 1
  simp_rw [koszul m two tf co, map_mul, map_sub, map_add, m.symm _ k]
  unfold force
  simp only [Finset.mul_sum, sub_mul, add_mul, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [p.quadratic_swap (fun i j ↦ p.pull half * p.pull (d i (g k j)))]
  simp only [sub_add_cancel, mul_assoc, ← Finset.mul_sum, ← add_mul, p.pull_two two, one_mul]

theorem euler_iff_geodesic [DecidableEq I] (m : Metric g h) (two : half + half = 1)
    (tf : TorsionFree Γ) (co : Compatible d g Γ) :
    p.EulerLagrange g half ↔ p.Geodesic Γ := by
  unfold EulerLagrange
  simp_rw [p.d_momentum m two tf co, add_eq_right]
  constructor
  · intro el a
    rw [← raise_lower (p.pull_metric m) (p.acceleration Γ) a]
    change (∑ b, p.pull (h a b) * p.lower g (p.acceleration Γ) b) = 0
    simp [el]
  · intro geo k
    simp [lower, geo _]

theorem speedSq_expansion :
    p.speedSq g = ∑ k, p.momentum g k * p.v k := by
  unfold speedSq momentum lower
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Coefficient of the first-order perturbation of the quadratic Lagrangian. -/
def variation (g : I → I → A) (half : A) (w z : I → B) : B :=
  p.pull half * (∑ i, ∑ j,
    ((∑ k, p.pull (d k (g i j)) * w k) * p.v i * p.v j +
      p.pull (g i j) * z i * p.v j + p.pull (g i j) * p.v i * z j))

theorem variation_formula [DecidableEq I] (m : Metric g h) (two : half + half = 1)
    (w z : I → B) :
    p.variation g half w z =
      (∑ k, p.force g half k * w k) + ∑ k, p.momentum g k * z k := by
  unfold variation momentum force lower
  simp only [Finset.sum_mul, Finset.sum_add_distrib]
  have quadratic :
      p.pull half * (∑ i, ∑ j, ∑ k, p.pull (d k (g i j)) * w k * p.v i * p.v j) =
      ∑ k, (p.pull half * (∑ i, ∑ j, p.pull (d k (g i j)) * p.v i * p.v j)) * w k := by
    calc
      _ = p.pull half * ∑ i, ∑ k, ∑ j, p.pull (d k (g i j)) * w k * p.v i * p.v j := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul]
        simp only [Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
  have rightSide :
      (∑ i, ∑ j, p.pull (g i j) * p.v i * z j) =
      ∑ i, ∑ j, p.pull (g i j) * p.v j * z i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [m.symm i j]
  have leftSide :
      (∑ i, ∑ j, p.pull (g i j) * z i * p.v j) =
      ∑ i, ∑ j, p.pull (g i j) * p.v j * z i := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [leftSide, rightSide, add_assoc, mul_add, quadratic, mul_add, ← add_mul, p.pull_two two, one_mul]

theorem speedSq_derivative [DecidableEq I] (m : Metric g h) (two : half + half = 1) :
    p.dt (p.speedSq g) = 2 * ((∑ k, p.force g half k * p.v k) +
      ∑ k, p.momentum g k * p.dt (p.v k)) := by
  rw [← p.variation_formula m two p.v (fun k ↦ p.dt (p.v k))]
  unfold variation speedSq
  rw [← mul_assoc, two_mul, p.pull_two two, one_mul]
  simp only [map_sum, p.prod, p.chain, add_mul]

/-- Stationarity of the quadratic Lagrangian forces its first integral.
Only the pullback chain rule enters here, not the connection. -/
theorem euler_conservation [DecidableEq I] (m : Metric g h) (two : half + half = 1)
    (el : p.EulerLagrange g half) : p.dt (p.speedSq g) = 0 := by
  have hdt : p.dt (p.speedSq g) = 2 * p.dt (p.speedSq g) := by
    conv => lhs; rw [p.speedSq_derivative m two]
    conv => rhs; rw [p.speedSq_expansion]
    simp only [map_sum, p.prod, el _, Finset.sum_add_distrib]
  rw [two_mul] at hdt
  exact add_left_cancel (hdt.symm.trans (add_zero _).symm)

theorem speedSq_conserved [DecidableEq I] (m : Metric g h) (two : half + half = 1)
    (tf : TorsionFree Γ) (co : Compatible d g Γ) (geo : p.Geodesic Γ) :
    p.dt (p.speedSq g) = 0 :=
  p.euler_conservation m two ((p.euler_iff_geodesic m two tf co).mpr geo)

theorem lagrangian_conserved [DecidableEq I] (m : Metric g h) (two : half + half = 1)
    (tf : TorsionFree Γ) (co : Compatible d g Γ) (geo : p.Geodesic Γ) :
    p.dt (p.lagrangian g half) = 0 := by
  have hdt : p.dt (p.pull half) = 0 := by
    have hu := p.prod 1 1
    simp only [one_mul, mul_one] at hu
    have unit : p.dt 1 = 0 := add_left_cancel (hu.symm.trans (add_zero _).symm)
    calc
      _ = (p.pull half + p.pull half) * p.dt (p.pull half) := by rw [p.pull_two two, one_mul]
      _ = p.pull half * (p.dt (p.pull half) + p.dt (p.pull half)) := by ring
      _ = 0 := by rw [← map_add, p.pull_two two, unit, mul_zero]
  rw [lagrangian, p.prod, hdt, p.speedSq_conserved m two tf co geo, zero_mul, mul_zero, add_zero]

/-- Linearize the pulled metric in direction w and perturb the velocity by z. -/
def varied (g : I → I → A) (half : A) (ε : B) (w z : I → B) : B :=
  p.pull half * (∑ i, ∑ j,
    (p.pull (g i j) + ε * (∑ k, p.pull (d k (g i j)) * w k)) *
    (p.v i + ε * z i) * (p.v j + ε * z j))

private theorem linearize {ε : B} (nil : ε * ε = 0) (a b c x y z : B) :
    (a + ε * x) * (b + ε * y) * (c + ε * z) =
    a * b * c + ε * (x * b * c + a * y * c + a * b * z) := by
  calc
    _ = a * b * c + ε * (x * b * c + a * y * c + a * b * z) +
      (ε * ε) * (x * y * c + x * b * z + a * y * z + ε * x * y * z) := by ring
    _ = _ := by rw [nil, zero_mul, add_zero]

theorem first_variation [DecidableEq I] (m : Metric g h) (two : half + half = 1)
    {ε : B} (nil : ε * ε = 0) (w z : I → B) :
    p.varied g half ε w z = p.lagrangian g half +
      ε * ((∑ k, p.force g half k * w k) + ∑ k, p.momentum g k * z k) := by
  rw [← p.variation_formula m two w z]
  unfold varied lagrangian speedSq variation
  simp only [linearize nil, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A pointwise first-variation identity with an explicit boundary term. -/
theorem variation_iff_geodesic [DecidableEq I] (m : Metric g h) (two : half + half = 1)
    (tf : TorsionFree Γ) (co : Compatible d g Γ) :
    (∀ w : I → B, p.variation g half w (fun i ↦ p.dt (w i)) =
      p.dt (∑ k, p.momentum g k * w k)) ↔ p.Geodesic Γ := by
  rw [← p.euler_iff_geodesic m two tf co]
  simp only [variation_formula p m two, map_sum, p.prod, Finset.sum_add_distrib, add_left_inj]
  constructor
  · intro eq k
    have test := eq (fun j ↦ if j = k then 1 else 0)
    simpa using test.symm
  · intro el w
    simp_rw [el _]

end Curve
end GR
