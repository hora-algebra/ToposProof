import GR.SheafFormDescent

/-!
# The exterior derivative on spacetime plots

Exterior differentiation is characterized by its values on plots of
arbitrary dimension. It commutes with every map of the spacetime
sheaves. No invertibility or constant-rank condition is needed.
-/
noncomputable section
namespace GR.Synthetic.Formal.Forms
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {U : Domain K}
  {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (J → ℝ) N]
  [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]

def zero (X : Space.{0}) (h : Fans X) (n : ℕ) : DifferentialForm X n :=
  internal h (Form.zero X n)

variable [DecidableEq I]

def exterior (a : DifferentialForm (glued I M) n) : DifferentialForm (glued I M) (n+1) :=
  internal (glued_fans I M) (Form.globalD (external a))

theorem d_internal (a : Form (glued I M) n) :
    exterior (internal (glued_fans I M) a) = internal (glued_fans I M) (Form.globalD a) := by
  unfold exterior
  rw [show external (internal (glued_fans I M) a) = a from
    (correspondence I M n).symm_apply_apply a]

theorem d_d (a : DifferentialForm (glued I M) n) :
    exterior (exterior a) = zero (glued I M) (glued_fans I M) (n+2) := by
  rw [show exterior a = internal (glued_fans I M) (Form.globalD (external a)) from rfl,
    d_internal,Form.global_d_d]
  rfl

theorem param_d [DecidableEq K] (a : DifferentialForm (glued I M) n)
    (p : Plot U (glued I M)) : param p (exterior a) = Form.exterior (param p a) := by
  apply Form.local_eq
  intro x
  obtain ⟨V,i,m,q,e⟩ := local_plot p x
  refine ⟨V,i,m,?_⟩
  unfold Form.cut
  rw [← Form.d_pull,← param_pre, ← param_pre, ← e]
  have k : param (completeMap q) a = Form.pull (glued_fans I M) q (external a) :=
    (congrArg (param (completeMap q)) ((correspondence I M n).apply_symm_apply a).symm).trans
      (param_internal _ _ _)
  rw [k, exterior, param_internal, Form.d_param]

theorem d_unique (a : DifferentialForm (glued I M) n) (b : DifferentialForm (glued I M) (n+1))
    (h : ∀ {K : Type} [Fintype K] [DecidableEq K] {U : Domain K} (p : Plot U (glued I M)),
      param p b = Form.exterior (param p a)) : b = exterior a :=
  by_chart fun p => (h (completeMap (into I p))).trans (param_d a _).symm

theorem d_pull [DecidableEq J] (f : Morph (plots I M) (plots J N))
    (a : DifferentialForm (glued J N) n) :
    pull f (exterior a) = exterior (pull f a) := by
  apply d_unique
  intro K _ _ U p
  rw [param_pull,param_pull,param_d]

theorem ordinary_d [DecidableEq K] (a : DifferentialForm (glued I M) n)
    (p : Plot U (glued I M)) (x : Point U) :
    Form.ordinary (param p (exterior a)) x.val =
      extDeriv (Form.ordinary (param p a)) x.val := by
  rw [param_d,Form.ordinary_d]

end GR.Synthetic.Formal.Forms
