import GR.FormLinearity

/-!
# Linearity on the associated sheaf

The pointwise sum and real scalar multiplication preserve alternating
functions of internal paths. The pullback laws hold without chart
choices and the derivative laws follow from the plot characterization.
-/
noncomputable section
namespace GR.Synthetic.Formal.Forms
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
variable {X Y : Space.{0}} {n : ℕ} {I : Type} [Fintype I] {U : Domain I}
  {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def sumPaths (a b : OnPaths X (Fin n)) : OnPaths X (Fin n) where
  app z := a.app z + b.app z
  natural φ z := (map_add (subst φ) _ _).trans (congrArg₂ (· + ·) (a.natural φ z) (b.natural φ z))

def scalePaths (r : ℝ) (a : OnPaths X (Fin n)) : OnPaths X (Fin n) where
  app {A} z := real A r * a.app z
  natural φ z := (map_mul (subst φ) _ _).trans (congrArg₂ (· * ·)
    (real_natural φ r) (a.natural φ z))

theorem sum_paths (a b : Form X n) :
    sumPaths (onPaths a) (onPaths b) = onPaths (Form.plus a b) := by
  apply coefficient_ext
  intro W z
  exact (congrArg₂ (· + ·) (tensorOf_read a.val W z) (tensorOf_read b.val W z)).trans
    (tensorOf_read (Form.plus a b).val W z).symm

theorem scale_paths (a : Form X n) (r : ℝ) :
    scalePaths r (onPaths a) = onPaths (Form.times r a) := by
  apply coefficient_ext
  intro W z
  exact (congrArg (W.alg.scalar r * ·) (tensorOf_read a.val W z)).trans
    (tensorOf_read (Form.times r a).val W z).symm

theorem param_sum_paths (a b : DifferentialForm X n) (p : Plot U X) :
    pre p (sumPaths a.val b.val) = onPaths (Form.plus (param p a) (param p b)) := by
  change sumPaths (pre p a.val) (pre p b.val) = _
  rw [param_spec,param_spec,sum_paths]

theorem param_scale_paths (a : DifferentialForm X n) (r : ℝ) (p : Plot U X) :
    pre p (scalePaths r a.val) = onPaths (Form.times r (param p a)) := by
  change scalePaths r (pre p a.val) = _
  rw [param_spec,scale_paths]

def plus (a b : DifferentialForm X n) : DifferentialForm X n :=
  ⟨sumPaths a.val b.val,fun p => ⟨_,param_sum_paths a b p⟩⟩

def times (r : ℝ) (a : DifferentialForm X n) : DifferentialForm X n :=
  ⟨scalePaths r a.val,fun p => ⟨_,param_scale_paths a r p⟩⟩

theorem param_plus (a b : DifferentialForm X n) (p : Plot U X) :
    param p (plus a b) = Form.plus (param p a) (param p b) := by
  classical
  exact paths_injective ((param_spec p (plus a b)).symm.trans (param_sum_paths a b p))

theorem param_times (a : DifferentialForm X n) (r : ℝ) (p : Plot U X) :
    param p (times r a) = Form.times r (param p a) := by
  classical
  exact paths_injective ((param_spec p (times r a)).symm.trans (param_scale_paths a r p))

theorem pull_plus (f : Morph (complete X) (complete Y)) (a b : DifferentialForm Y n) :
    pull f (plus a b) = plus (pull f a) (pull f b) := rfl

theorem pull_times (f : Morph (complete X) (complete Y)) (a : DifferentialForm Y n) (r : ℝ) :
    pull f (times r a) = times r (pull f a) := rfl

variable [DecidableEq I]

theorem d_plus (a b : DifferentialForm (glued I M) n) :
    exterior (plus a b) = plus (exterior a) (exterior b) := by
  symm
  apply d_unique
  intro J _ _ V p
  rw [param_plus,param_plus,param_d,param_d,Form.d_plus]

theorem d_times (a : DifferentialForm (glued I M) n) (r : ℝ) :
    exterior (times r a) = times r (exterior a) := by
  symm
  apply d_unique
  intro J _ _ V p
  rw [param_times,param_times,param_d,Form.d_times]

end GR.Synthetic.Formal.Forms
