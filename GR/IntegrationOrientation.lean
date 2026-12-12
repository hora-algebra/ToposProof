import GR.BoundarySquared
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Orientation under reparametrization

The top component transforms by the signed Jacobian. Use the absolute
Jacobian in the real change of variables theorem to recover the sign
in the formula for integration. Injectivity is needed on the parameter
box only. The spacetime plot itself can have self-intersections.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth Formal Formal.Forms Set MeasureTheory
variable {n : ℕ} {X : Space.{0}}

theorem top_map (a : Form.Alt (Fin n) n) (L : Coord n →L[ℝ] Coord n) :
    a (fun k => L (dir k)) = L.det * a dir := by
  let e := Pi.basisFun ℝ (Fin n)
  have b : ⇑e = dir := funext (Pi.basisFun_apply _ _)
  let f := a.toAlternatingMap
  change f (L.toLinearMap ∘ dir) = LinearMap.det L.toLinearMap * f dir
  rw [← b]
  conv_lhs => rw [f.eq_smul_basis_det e]
  rw [smul_apply,e.det_comp,e.det_self, mul_one, smul_eq_mul,mul_comm]

theorem Box.density_pull (b c : Box n) (F : Map b.dom c.dom) (a : Form (openSpace c.dom) n)
    {x : Coord n} (h : x ∈ b.dom.carrier) :
    b.density (Form.pull (Tensor.chart_fans _) (realizeMap F) a) x =
      (fderiv ℝ F.fn x).det * c.density a (F.fn x) := by
  let y : Point b.dom := ⟨x,h⟩
  change Form.ordinary _ y.val dir = _
  rw [Form.pull_at]
  exact top_map (Form.ordinary a (F.fn x)) _

theorem Box.transform (b c : Box n) (F : Map b.dom c.dom)
    (a : Form (openSpace c.dom) n) (hinj : InjOn F.fn (Icc b.lo b.hi))
    (onto : F.fn '' Icc b.lo b.hi = Icc c.lo c.hi) (s : ℝ)
    (sign : ∀ x ∈ Icc b.lo b.hi, (fderiv ℝ F.fn x).det = s * |(fderiv ℝ F.fn x).det|) :
    b.integral (Form.pull (Tensor.chart_fans _) (realizeMap F) a) = s * c.integral a := by
  have h (x : Coord n) (hx : x ∈ Icc b.lo b.hi) :
      HasFDerivWithinAt F.fn (fderiv ℝ F.fn x) (Icc b.lo b.hi) x :=
    ((F.smooth.contDiffAt (b.dom.isOpen.mem_nhds
      (b.inside hx))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have t := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_Icc h hinj
    (c.density a)
  rw [onto] at t
  unfold integral
  rw [t, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  rw [density_pull _ _ _ _ (b.inside hx),sign x hx,mul_assoc]
  rfl

namespace Cell
variable (c : Cell X n) (b : Box n) (F : Map b.dom c.box.dom)

def reparam : Cell X n := ⟨b,c.plot.comp (completeMap (realizeMap F))⟩

theorem transform (a : DifferentialForm X n) (hinj : InjOn F.fn (Icc b.lo b.hi))
    (onto : F.fn '' Icc b.lo b.hi = Icc c.box.lo c.box.hi) (s : ℝ)
    (sign : ∀ x ∈ Icc b.lo b.hi, (fderiv ℝ F.fn x).det = s * |(fderiv ℝ F.fn x).det|) :
    (c.reparam b F).integrate a = s * c.integrate a := by
  change b.integral (param (c.plot.comp (completeMap (realizeMap F))) a) = _
  rw [param_pre]
  exact b.transform c.box F _ hinj onto s sign

theorem preserve (a : DifferentialForm X n) (hinj : InjOn F.fn (Icc b.lo b.hi))
    (onto : F.fn '' Icc b.lo b.hi = Icc c.box.lo c.box.hi)
    (h : ∀ x ∈ Icc b.lo b.hi, 0 ≤ (fderiv ℝ F.fn x).det) :
    (c.reparam b F).integrate a = c.integrate a := by
  rw [c.transform b F a hinj onto 1 (fun x hx => by rw [one_mul,abs_of_nonneg (h x hx)]),
    one_mul]

theorem reverse (a : DifferentialForm X n) (hinj : InjOn F.fn (Icc b.lo b.hi))
    (onto : F.fn '' Icc b.lo b.hi = Icc c.box.lo c.box.hi)
    (h : ∀ x ∈ Icc b.lo b.hi, (fderiv ℝ F.fn x).det ≤ 0) :
    (c.reparam b F).integrate a = -c.integrate a := by
  rw [c.transform b F a hinj onto (-1)
    (fun x hx => by rw [neg_one_mul,abs_of_nonpos (h x hx),neg_neg]),neg_one_mul]

end Cell
end GR.Synthetic.Cubical
