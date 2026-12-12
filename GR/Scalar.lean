import GR.Tensor
import GR.Inverse

/-!
Minimally coupled scalar matter. The potential is given by its value and
derivative along a field. The quadratic specialization uses only ring laws.
-/
namespace GR

variable {A : Type*} {I : Type*} [CommRing A] [Fintype I]

/-- Covariant Hessian of a scalar. -/
def hessian (d : I → A → A) (Γ : I → I → I → A) (φ : A) (i j : I) : A :=
  d i (d j φ) - ∑ a, Γ a i j * d a φ

/-- The metric trace of the covariant Hessian. -/
def box (d : I → A → A) (Γ : I → I → I → A) (h : I → I → A) (φ : A) : A :=
  trace h (hessian d Γ φ)

/-- The covariant tensor dφ ⊗ dφ. -/
def gradSq (d : I → A → A) (φ : A) (i j : I) : A := d i φ * d j φ

/-- The potential V is evaluated at φ. -/
def scalarStress (d : I → A → A) (g h : I → I → A) (half φ V : A) (i j : I) : A :=
  gradSq d φ i j + (-(half * trace h (gradSq d φ) + V)) * g i j

variable {g h : I → I → A} {d : I → A → A} {Γ : I → I → I → A}
  {half φ V V' : A}

theorem hessian_symm (hd : Partial d) (tf : TorsionFree Γ) (φ : A) (i j : I) :
    hessian d Γ φ i j = hessian d Γ φ j i := by
  unfold hessian
  rw [hd.comm i j φ]
  simp only [tf _ i j]

theorem cov2_gradSq (hd : Partial d) (Γ : I → I → I → A) (φ : A) (i b j : I) :
    cov2 d Γ (gradSq d φ) i b j =
      hessian d Γ φ i b * d j φ + d b φ * hessian d Γ φ i j := by
  unfold cov2 gradSq hessian
  rw [hd.mul, Finset.sum_add_distrib, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
  have eq : (∑ a, Γ a i j * (d b φ * d a φ)) = ∑ a, d b φ * (Γ a i j * d a φ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [eq]
  simp only [mul_assoc]
  ring

variable [DecidableEq I]

theorem scalarStress_symm (m : Metric g h) (d : I → A → A) (half φ V : A) (i j : I) :
    scalarStress d g h half φ V i j = scalarStress d g h half φ V j i := by
  unfold scalarStress gradSq
  rw [m.symm i j, mul_comm (d i φ) (d j φ)]

theorem div_gradSq (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (tf : TorsionFree Γ) (two : half + half = 1) (φ : A) (j : I) :
    div d Γ h (gradSq d φ) j =
      box d Γ h φ * d j φ + half * d j (trace h (gradSq d φ)) := by
  let mixed := ∑ i, ∑ b, h i b * (d b φ * hessian d Γ φ i j)
  have left : (∑ i, ∑ b, h i b * (hessian d Γ φ j i * d b φ)) = mixed := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hessian_symm hd tf φ j i, mul_comm (d b φ) (hessian d Γ φ i j)]
  have right : (∑ i, ∑ b, h i b * (d i φ * hessian d Γ φ j b)) = mixed := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hessian_symm hd tf φ j i, m.invSymm b i]
  have kg : half * d j (trace h (gradSq d φ)) = mixed := by
    rw [d_trace m hd co]
    simp only [cov2_gradSq hd, mul_add, Finset.sum_add_distrib]
    rw [left, right, ← add_mul, two, one_mul]
  rw [kg]
  unfold div box trace
  simp only [cov2_gradSq hd, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rfl

/-- Off-shell divergence for a potential satisfying the chain rule along φ. -/
theorem div_scalarStress (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (tf : TorsionFree Γ) (two : half + half = 1)
    (chain : ∀ j, d j V = V' * d j φ) (j : I) :
    div d Γ h (scalarStress d g h half φ V) j = (box d Γ h φ - V') * d j φ := by
  unfold scalarStress
  rw [div_add_metric m hd co (gradSq d φ) (-(half * trace h (gradSq d φ) + V)) j,
    div_gradSq m hd co tf two, hd.neg, hd.add, hd.mul, hd.half two, chain]
  ring

/-- Quadratic potential with constant mass squared μ. -/
theorem div_kleinGordon (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (tf : TorsionFree Γ) (two : half + half = 1) (μ φ : A) (const : ∀ i, d i μ = 0)
    (j : I) :
    div d Γ h (scalarStress d g h half φ (half * μ * (φ * φ))) j =
      (box d Γ h φ - μ * φ) * d j φ := by
  refine div_scalarStress m hd co tf two ?_ j
  intro i
  simp only [hd.mul, hd.half two, const]
  calc
    _ = (half + half) * (μ * φ * d i φ) := by ring
    _ = _ := by rw [two, one_mul]

/-- Every solution of the Klein–Gordon equation has conserved scalar stress. -/
theorem kleinGordon_conserved (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (tf : TorsionFree Γ) (two : half + half = 1) (μ φ : A) (const : ∀ i, d i μ = 0)
    (kg : box d Γ h φ = μ * φ) (j : I) :
    div d Γ h (scalarStress d g h half φ (half * μ * (φ * φ))) j = 0 := by
  rw [div_kleinGordon m hd co tf two μ φ const, kg, sub_self, zero_mul]

end GR
