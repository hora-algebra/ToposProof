import GR.OrientedBox
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Stokes on an oriented box with a neighbourhood of definition

Take the signed components obtained by omitting one coordinate vector.
Their divergence is the top coefficient of the synthetic exterior
derivative. The face terms are integrals of the actual pullbacks to
lower-dimensional parameter boxes. No global extension of the form
or nondegeneracy of the box is assumed.
-/
noncomputable section
namespace GR.Synthetic.Cubical.Box
open GR.Smooth Set MeasureTheory
open scoped ContDiff
variable {n : ℕ}

def density (b : Box n) (a : Form (openSpace b.dom) n) (x : Coord n) : ℝ :=
  Form.ordinary a x dir

def integral (b : Box n) (a : Form (openSpace b.dom) n) : ℝ :=
  ∫ x in Icc b.lo b.hi, b.density a x

theorem integrable (b : Box n) (a : Form (openSpace b.dom) n) :
    IntegrableOn (b.density a) (Icc b.lo b.hi) := by
  have h := (Form.smooth_iff _).mp (Form.regular a) id
  exact (h.continuousOn.mono b.inside).integrableOn_Icc

variable (b : Box (n+1)) (a : Form (openSpace b.dom) n)

def onFace (i : Fin (n+1)) (upper : Bool) : Form (openSpace (b.face i upper).dom) n :=
  Form.pull (Tensor.chart_fans _) (realizeMap (b.inclusion i upper)) a

def component (i : Fin (n+1)) (x : Coord (n+1)) : ℝ :=
  Form.ordinary a x (i.removeNth dir)

theorem component_smooth (i : Fin (n+1)) : ContDiffOn ℝ ∞ (b.component a i) b.dom.carrier :=
  (Form.smooth_iff _).mp (Form.regular a) i.succAbove

theorem face_density (i : Fin (n+1)) (upper : Bool) (x : Coord n)
    (hx : x ∈ Icc (b.face i upper).lo (b.face i upper).hi) :
    (b.face i upper).density (b.onFace a i upper) x =
      b.component a i (insert i (b.endpoint i upper) x) := by
  let y : Point (b.face i upper).dom := ⟨x,(b.face i upper).inside hx⟩
  change Form.ordinary (b.onFace a i upper) y.val dir = _
  rw [onFace,Form.pull_at]
  change Form.ordinary a _ (fun k => fderiv ℝ (insert i (b.endpoint i upper)) x (dir k)) = _
  simp only [insert_axis]
  rfl

theorem face_integral (i : Fin (n+1)) (upper : Bool) :
    (∫ x in Icc (b.lo ∘ i.succAbove) (b.hi ∘ i.succAbove),
      sign i * b.component a i (insert i (b.endpoint i upper) x)) =
      sign i * (b.face i upper).integral (b.onFace a i upper) := by
  rw [integral_const_mul, integral]
  exact congrArg (sign i * ·) (setIntegral_congr_fun measurableSet_Icc
    (fun x h => (b.face_density a i upper x h).symm))

def flux (i : Fin (n+1)) (x : Coord (n+1)) : ℝ := sign i * b.component a i x

theorem flux_smooth (i : Fin (n+1)) : ContDiffOn ℝ ∞ (b.flux a i) b.dom.carrier :=
  contDiffOn_const.mul (b.component_smooth a i)

theorem divergence (x : Coord (n+1)) (hx : x ∈ b.dom.carrier) :
    (∑ i, fderiv ℝ (b.flux a i) x (dir i)) = b.density (Form.exterior a) x := by
  let y : Point b.dom := ⟨x,hx⟩
  change _ = Form.ordinary (Form.exterior a) y.val dir
  rw [Form.ordinary_d,extDeriv_apply (((Form.regular a).contDiffAt
    (b.dom.isOpen.mem_nhds hx)).differentiableAt (by simp))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := ((b.component_smooth a i).contDiffAt
    (b.dom.isOpen.mem_nhds hx)).differentiableAt (by simp)
  unfold flux
  rw [fderiv_const_mul h]
  simp only [smul_apply,smul_eq_mul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_one]
  rfl

theorem stokes :
    b.integral (Form.exterior a) =
      ∑ i, sign i * ((b.face i true).integral (b.onFace a i true) -
        (b.face i false).integral (b.onFace a i false)) := by
  have e : EqOn (fun x => ∑ i, fderiv ℝ (b.flux a i) x (Pi.single i 1))
      (b.density (Form.exterior a)) (Icc b.lo b.hi) :=
    fun x h => b.divergence a x (b.inside h)
  have k := integral_divergence_of_hasFDerivAt_off_countable' b.lo b.hi b.ordered
    (b.flux a) (fun i => fderiv ℝ (b.flux a i)) ∅ countable_empty
    (fun i => (b.flux_smooth a i).continuousOn.mono b.inside)
    (by
      intro x hx i
      have m : x ∈ Icc b.lo b.hi :=
        ⟨fun j => (hx.1 j (mem_univ _)).1.le,fun j => (hx.1 j (mem_univ _)).2.le⟩
      exact (((b.flux_smooth a i).contDiffAt (b.dom.isOpen.mem_nhds
        (b.inside m))).differentiableAt (by simp)).hasFDerivAt)
    ((b.integrable (Form.exterior a)).congr_fun e.symm measurableSet_Icc)
  refine (setIntegral_congr_fun measurableSet_Icc e).symm.trans (k.trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub]
  exact congrArg₂ (· - ·) (b.face_integral a i true) (b.face_integral a i false)

end GR.Synthetic.Cubical.Box
