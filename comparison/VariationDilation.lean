import comparison.VariationGauge
import comparison.DualVacuum
import GR.Minkowski

/-! The perturbation (1 + ε) η of the flat metric. It is the Lie derivative
of η along half the position field, so it solves the linearized vacuum
equation. It is nonzero, and at every ordinary point of the disk it agrees
with the constant family. Equality of metrics and isometry thus differ. -/
namespace ToposProof.Gravity.Relative.First
open GR.Synthetic GR.Synthetic.Formal GR.Smooth
open Base Model Four Coordinates Koszul Chart
open TrivSqZeroExt
open Families (Label Spacetime)
open scoped DualNumber ContDiff
noncomputable section

/-- The flat metric in the ring of smooth functions. -/
def flatMetric (i j : K) : Smooth := Minkowski.eta i j

/-- The unit time field. -/
def time (i : K) : Smooth := GR.axis 0 i

abbrev halfUnit : Smooth := chartHalf whole

/-- The constant family over D. -/
def rest : Perturbed where
  g i j := plainEquiv (flatMetric i j)
  h _ _ := zeroFunction
  u i := plainEquiv (time i)
  w _ := zeroFunction

/-- The metric (1 + ε) η with the unit observer (1 - ε/2) ∂₀. -/
def dilation : Perturbed where
  g i j := plainEquiv (flatMetric i j)
  h i j := plainEquiv (flatMetric i j)
  u i := plainEquiv (time i)
  w i := plainEquiv (-(halfUnit * time i))

/-- The vector field x/2. -/
def radial (i : Label) : SmoothFunction := plainEquiv (halfUnit * place i)

theorem zero_ring : plainEquiv.symm zeroFunction = (0 : Smooth) :=
  plain_injective ((plain_symm _).trans (map_zero plain).symm)

theorem flat_constant (i j k : K) : diff i (flatMetric j k) = 0 := Minkowski.constant i j k

theorem half_double : halfUnit + halfUnit = 1 := GR.Synthetic.half_add _

theorem radial_slope (i k : K) : diff i (halfUnit * place k) = if i = k then halfUnit else 0 := by
  rw [diff_partial.mul, diff_partial.half half_double, zero_mul, zero_add, diff_place, mul_ite,
    mul_one, mul_zero]

theorem time_constant (i k : K) : diff i (time k) = 0 := by
  unfold time GR.axis
  split
  · exact diff_partial.one i
  · exact diff_partial.zero i

/-- The dilation is the constant family moved by the first-order flow of x/2. -/
theorem dilation_moved : rest.moved radial = dilation := by
  have r (i : K) : plainEquiv.symm (radial i) = halfUnit * place i := plainEquiv.symm_apply_apply _
  have lie (i j : K) : shiftTensor radial rest.g rest.h i j = dilation.h i j := by
    apply plainEquiv.symm.injective
    rw [shiftTensor_ring]
    simp only [r, rest, dilation, zero_ring, Equiv.symm_apply_apply, Linear.lie, flat_constant,
      mul_zero, Finset.sum_const_zero, zero_add, radial_slope, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← add_mul, half_double, one_mul]
  have move (i : K) : shiftVector radial rest.u rest.w i = dilation.w i := by
    apply plainEquiv.symm.injective
    rw [shiftVector_ring]
    simp only [r, rest, dilation, zero_ring, Equiv.symm_apply_apply, bracket, time_constant,
      mul_zero, zero_sub, zero_add, radial_slope, mul_ite, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [mul_comm]
  unfold Perturbed.moved
  rw [funext fun i => funext fun j => lie i j, funext move]
  rfl

/-- The constant family is a variation of the flat vacuum. -/
theorem rest_variation : FirstVariation (vacuumData zeroFunction) rest := by
  apply (smooth_iff _ _).mp
  have flat : Linear.ricciOf diff flatMetric flatMetric halfUnit = 0 := Minkowski.ricci_zero
  simp only [rest, vacuumData, zero_ring, Equiv.symm_apply_apply]
  refine ⟨⟨flatMetric, Minkowski.inverse, fun _ _ => trivial, fun i j => ?_,
    Linear.linearizedField_zero diff_partial _ _ _ _ _ _⟩, Minkowski.signature, fun x => ?_⟩
  · change GR.einstein flatMetric flatMetric (Linear.ricciOf diff flatMetric flatMetric halfUnit)
      halfUnit 0 i j = 0 * 0
    rw [flat]
    simp [GR.einstein, GR.trace]
  · exact (Minkowski.inertial x).trans_lt (by norm_num)

/-- The dilation solves the linearized vacuum equation at the flat metric. -/
theorem dilation_variation : FirstVariation (vacuumData zeroFunction) dilation := by
  rw [← dilation_moved]
  refine (gauge_vacuum radial zeroFunction ?_ rest).mpr rest_variation
  have z (i : Label) : Families.partialD i 0 = 0 := by
    funext v
    change fderiv ℝ (fun _ => (0 : ℝ)) v _ = 0
    simp
  change ∑ k, (radial k).val * Families.partialD k 0 = 0
  simp [z]

/-- The perturbation is η itself, the Lie derivative of η, and is not zero. -/
theorem dilation_nonzero : dilation.h = dilation.g ∧
    dilation.h = shiftTensor radial rest.g rest.h ∧ dilation.h ≠ rest.h := by
  refine ⟨rfl, congrArg Perturbed.h dilation_moved.symm, fun e => ?_⟩
  have k : flatMetric 1 1 = 0 := by
    have k := congrArg plainEquiv.symm (congrFun (congrFun e 1) 1)
    exact ((plainEquiv.symm_apply_apply _).symm.trans k).trans zero_ring
  have o : flatMetric 1 1 = 1 := by
    simp [flatMetric, Minkowski.eta, GR.diag, Minkowski.signs]
    rfl
  rw [o] at k
  have v := congrFun (congrArg plain k) 0
  rw [map_one, map_zero] at v
  exact one_ne_zero v

/-- The two families are different sections over D × ℝ⁴ and have the same
restriction to every ordinary point of D. -/
theorem dilation_points : dilation.over ≠ rest.over ∧
    ∀ t : Hom terminal delta, along t dilation.over = along t rest.over :=
  ⟨fun e => dilation_nonzero.2.2 (congrArg Perturbed.h (components.injective e)),
    fun t => ordinary_forgets t _ _ rfl rfl⟩

theorem flat_at (i j : K) {A : Stage} (x : (Region whole).space.obj A) :
    atPlot x (flatMetric i j) = if i = j then Lorentz.sign (R.obj A) i else 0 := by
  unfold flatMetric Minkowski.eta GR.diag Minkowski.signs Lorentz.sign
  split_ifs
  · exact (map_neg (atPlot x) 1).trans (congrArg Neg.neg (map_one _))
  · exact map_one (atPlot x)
  · exact map_zero (atPlot x)

theorem time_at (i : K) {A : Stage} (x : (Region whole).space.obj A) :
    atPlot x (time i) = if i = 0 then 1 else 0 := by
  unfold time GR.axis
  split_ifs
  · exact map_one (atPlot x)
  · exact map_zero (atPlot x)

/-- These are the metric and observer of the earlier solution D → Sol with g = (1 + d) η and
observer (1 - d/2) ∂₀. -/
theorem dilation_config : dilation.over = fieldsOn (Dilation.config (E.ident delta)) := by
  have a : matrix dilation.over = (Dilation.metric (E.ident delta)).comp (E.fst delta V) := by
    apply Coordinates.ext
    intro i
    apply Coordinates.ext
    intro j
    apply Morph.ext
    intro A p
    have k := congrFun (congrFun (Dilation.coefficients (Dilation.up (E.ident delta)) p.1) i) j
    refine Eq.trans ?_ k.symm
    have e : entry₂ (matrix dilation.over) i j = dual (couple (flatMetric i j) (flatMetric i j)) := by
      rw [show matrix dilation.over = varied _ _ from rfl, varied_entry]
      simp only [dilation, Equiv.symm_apply_apply]
    change (entry₂ (matrix dilation.over) i j).app p = _
    rw [e, dual_app, Dilation.up_at, Dilation.diagonal]
    change atPlot _ (flatMetric i j) + _ * atPlot _ (flatMetric i j) = _
    rw [flat_at]
    split
    · change _ + inc.app p.1 * _ = (1 + inc.app p.1) * _
      ring
    · rw [mul_zero, add_zero]
  have b : velocity dilation.over =
      (Dilation.velocity (E.ident delta)).comp (E.fst delta V) := by
    apply Coordinates.ext
    intro i
    apply Morph.ext
    intro A p
    have k := congrFun (congrFun (Dilation.basis (Dilation.stretch (E.ident delta)) p.1) 0) i
    refine Eq.trans ?_ k.symm
    have e : Coordinates.read (velocity dilation.over) i =
        dual (couple (time i) (-(halfUnit * time i))) := by
      rw [show velocity dilation.over = moving _ _ from rfl, moving_eq, Coordinates.entry]
      simp only [dilation, Equiv.symm_apply_apply]
    rw [e, dual_app, Dilation.stretch_at, Dilation.scaled]
    change atPlot _ (time i) + _ * atPlot _ (-(halfUnit * time i)) = _
    rw [map_neg, map_mul, half_at, time_at]
    simp only [eq_comm (a := (0 : K))]
    split
    · rw [mul_one, mul_neg, mul_comm, sub_eq_add_neg]
      rfl
    · rw [mul_zero, neg_zero, mul_zero, add_zero]
  exact congrArg₂ (fun m v => E.pair m v) a b

#print axioms dilation_moved
#print axioms dilation_variation
#print axioms dilation_nonzero
#print axioms dilation_points
#print axioms dilation_config
end
end ToposProof.Gravity.Relative.First
