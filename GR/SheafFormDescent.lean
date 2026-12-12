import GR.SheafForms

/-!
# Reconstruction from sheaf forms

On a spacetime, testing parametrizations gives precisely the forms on
the original chart quotient. In particular the test for every plot
implies the simultaneous fan linearity identities on every formal
stage. Repeated internal paths give zero even on nonrepresentable plots.
-/
noncomputable section
namespace GR.Synthetic.Formal.Forms
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
variable {I : Type} [Fintype I] {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def chart (a : DifferentialForm (glued I M) n) (p : M) : Form (chartSpace I p) n :=
  param (completeMap (into I p)) a

theorem match_charts (a : DifferentialForm (glued I M) n) : Form.Matching (chart a) := by
  intro p q
  have e : (into I p).comp (leg I p q) = (into I q).comp (other I p q) :=
    Morph.ext fun _ => joined
  unfold chart
  rw [← param_pre, ← param_pre, ← complete_comp, ← complete_comp, e]

theorem by_chart {a b : DifferentialForm (glued I M) n}
    (h : ∀ p, chart a p = chart b p) : a = b := by
  apply Subtype.ext
  apply coefficient_ext
  intro W z
  obtain ⟨p,v,rfl⟩ := tuple_representatives z
  have k := (param_spec (completeMap (into I p)) a).trans
    ((congrArg onPaths (h p)).trans (param_spec (completeMap (into I p)) b).symm)
  rw [← pre_complete,← pre_complete,k]

def external (a : DifferentialForm (glued I M) n) : Form (glued I M) n :=
  Form.glue (chart a) (match_charts a)

theorem chart_internal (a : Form (glued I M) n) (p : M) :
    chart (internal (glued_fans I M) a) p = Form.chart a p :=
  param_internal _ _ _

def correspondence (I : Type) [Fintype I] (M : Type) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] (n : ℕ) :
    Form (glued I M) n ≃ DifferentialForm (glued I M) n where
  toFun := internal (glued_fans I M)
  invFun := external
  left_inv a := Form.by_chart fun p =>
    (Form.chart_glue _ (match_charts _) p).trans (chart_internal a p)
  right_inv b := by_chart fun p =>
    (chart_internal _ p).trans (Form.chart_glue _ (match_charts b) p)

theorem external_spec (a : DifferentialForm (glued I M) n) :
    onPaths (external a) = a.val :=
  congrArg Subtype.val ((correspondence I M n).apply_symm_apply a)

theorem linear (a : DifferentialForm (glued I M) n) : LinearOnTests a.val := by
  rw [← external_spec a]
  exact (tensorOf (external a).val).property

section
variable {X : Space.{0}} {A : Stage}

private def repeatAt (i j : Fin n) : Morph (based (complete X) (Fin n))
    (based (complete X) (Fin n)) where
  app z := ⟨z.base,fun k => z.leg (if k = i then j else k),
    fun k => z.origin (if k = i then j else k)⟩
  natural _ _ := rfl

private theorem repeated (a : Form X n) {i j : Fin n} (ne : i ≠ j) :
    (onPaths a).comp (repeatAt i j) = onPaths (Form.zero X n) := by
  apply coefficient_ext
  intro W z
  let r : PathTuple X (Fin n) W.alg :=
    ⟨z.atPoint,fun k => z.paths (if k = i then j else k), fun k => z.based _⟩
  have e : r.paths i = r.paths j := by simp [r, ne.symm]
  exact (tensorOf_read a.val W r).trans
    ((a.property r e ne).trans (tensorOf_read (Form.zero X n).val W z).symm)

theorem alternating (a : DifferentialForm (glued I M) n)
    (z : (based (plots I M) (Fin n)).obj A) {i j : Fin n}
    (e : z.leg i = z.leg j) (ne : i ≠ j) : a.val.app z = 0 := by
  have hz : (repeatAt (X:=glued I M) i j).app z = z := by
    refine Fibre.ext ?_ ?_
    · rfl
    intro k
    change z.leg (if k = i then j else k) = z.leg k
    split
    · subst k
      exact e.symm
    · rfl
  have h : onPaths (Form.zero (glued I M) n) =
      (⟨fun _ => 0,fun φ _ => map_zero (subst φ)⟩ : OnPaths (glued I M) (Fin n)) := by
    apply coefficient_ext
    intro W t
    exact (tensorOf_read (Form.zero _ _).val W t).trans (map_zero (read W (Arrow.id _))).symm
  rw [← external_spec a,← hz]
  exact congrArg (fun f => f.app z) ((repeated (external a) ne).trans h)

end
end GR.Synthetic.Formal.Forms
