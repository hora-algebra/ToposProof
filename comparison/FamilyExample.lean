import comparison.FamilyClassical
import comparison.FamilyCovariance
import GR.Causal

/-! A nonconstant family. For p > 0 the metric p · diag(-1,1,1,1) is flat, and
∂₀ is timelike. Different parameters give different metrics. -/
namespace ToposProof.Gravity.Families
open GR.Smooth
open scoped ContDiff
noncomputable section

/-- The positive half line. -/
def scales : Domain (Fin 1) :=
  ⟨{p | 0 < p 0}, isOpen_lt continuous_const (continuous_apply 0)⟩

def eta (i j : Label) : ℝ := if i = j then if i = 0 then -1 else 1 else 0

theorem smooth_constant {J : Type} [Fintype J] {P : Domain J} (r : ℝ) :
    JointlySmooth P fun _ _ => r := ⟨fun _ => r, contDiffOn_const, fun _ _ => rfl⟩

def vacuum : Prescribed scales where
  Λ _ _ := 0
  κ _ _ := 0
  S _ _ _ _ := 0
  smoothΛ := smooth_constant 0
  smoothκ := smooth_constant 0
  smoothS _ _ := smooth_constant 0

theorem partial_constant (i : Label) (r : ℝ) : partialD i (fun _ => r) = 0 := by
  funext v
  simp [partialD]

/-- A metric with constant coefficients has zero Ricci tensor. -/
theorem flat_ricci (m : Label → Label → ℝ) : ricci (fun i j _ => m i j) = 0 := by
  have c : christoffel (fun i j _ => m i j) = 0 := by
    funext a i j
    simp only [christoffel, GR.christoffel, partial_constant]
    simp
  have z (i : Label) : partialD i 0 = 0 := partial_constant i 0
  funext i j
  simp only [ricci, c, GR.ricci, GR.curvature, Pi.zero_apply, z]
  simp

theorem scaled_solves (p : ℝ) (h : 0 < p) :
    Solves (fun _ => 0) (fun _ => 0) (fun _ _ _ => 0) (fun i j _ => p * eta i j)
      (fun i _ => if i = 0 then 1 else 0) where
  symm i j _ := by
    unfold eta
    by_cases e : i = j
    · rw [e]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  lorentz _ := by
    have r : √p ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    refine ⟨LinearEquiv.smulOfNeZero ℝ (Label → ℝ) (√p)⁻¹ (inv_ne_zero r), fun u v => ?_⟩
    have s : (√p)⁻¹ * (√p)⁻¹ * p = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']
    simp only [LinearEquiv.smulOfNeZero_apply, Pi.smul_apply, smul_eq_mul, eta,
      GR.Synthetic.minkowski, Fin.sum_univ_four]
    simp
    linear_combination (-(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) * s
  timelike _ := by
    simp only [eta, Fin.sum_univ_four]
    simp [h]
  einstein i j v := by
    have s : scalar (fun i j _ => p * eta i j) = 0 := by
      funext w
      simp [scalar, flat_ricci, GR.trace]
    simp [flat_ricci, s]

/-- The family p ↦ (p · diag(-1,1,1,1), ∂₀). -/
def scaled : Family vacuum :=
  ⟨(fun i j p _ => p.val 0 * eta i j, fun i _ _ => if i = 0 then 1 else 0),
    fun i j => ⟨fun z => z.1 0 * eta i j,
      (((contDiff_apply ℝ (fun _ => ℝ) (0 : Fin 1)).comp contDiff_fst).mul
        contDiff_const).contDiffOn, fun _ _ => rfl⟩,
    fun _ => smooth_constant _, fun p => scaled_solves (p.val 0) p.property⟩

theorem scaled_varies {p q : Point scales} (v : Spacetime)
    (e : scaled.val.1 1 1 p v = scaled.val.1 1 1 q v) : p = q := by
  have k : p.val 0 = q.val 0 := by simpa [scaled, eta] using e
  exact Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0, k])

#print axioms scaled
#print axioms scaled_varies
end
end ToposProof.Gravity.Families
