import GR.FormPlots

/-!
# Differential forms on the sheaf of plots

A differential form has one scalar value on each tuple of internal
paths. Every parametrization by a smooth open must yield a multilinear
alternating function. This condition makes sense without choosing
coordinates on the target. Pullback uses the internal differential.
-/
noncomputable section
namespace GR.Synthetic.Formal.Forms
open GR.Smooth Spacetime
variable {I J : Type} [Fintype I] [Fintype J] {U : Domain I} {V : Domain J}
  {n : ℕ} {X Y Z : Space.{0}}

abbrev Plot (U : Domain I) (X : Space.{0}) :=
  Morph (complete (openSpace U)) (complete X)

def IsForm (a : OnPaths X (Fin n)) : Prop :=
  ∀ {I : Type} [Fintype I] {U : Domain I} (p : Plot U X),
    ∃ b : Form (openSpace U) n, pre p a = onPaths b

abbrev DifferentialForm (X : Space.{0}) (n : ℕ) := {a : OnPaths X (Fin n) // IsForm a}

def pull (f : Morph (complete X) (complete Y)) (b : DifferentialForm Y n) :
    DifferentialForm X n := ⟨pre f b.val,fun p => b.property (f.comp p)⟩

theorem pull_id (a : DifferentialForm X n) : pull (Morph.id _) a = a := by
  apply Subtype.ext
  apply Morph.ext
  intro A z
  exact congrArg a.val.app (Fibre.ext rfl fun _ => rfl)

theorem pull_comp (f : Morph (complete X) (complete Y)) (g : Morph (complete Y) (complete Z))
    (b : DifferentialForm Z n) : pull f (pull g b) = pull (g.comp f) b := rfl

def param (p : Plot U X) (a : DifferentialForm X n) : Form (openSpace U) n :=
  (a.property p).choose

theorem param_spec (p : Plot U X) (a : DifferentialForm X n) :
    pre p a.val = onPaths (param p a) := (a.property p).choose_spec

theorem param_pull (p : Plot U X) (f : Morph (complete X) (complete Y)) (b : DifferentialForm Y n) :
    param p (pull f b) = param (f.comp p) b := by
  classical
  exact paths_injective ((param_spec p (pull f b)).symm.trans (param_spec (f.comp p) b))

theorem param_pre (p : Plot U X) (a : DifferentialForm X n)
    (f : Morph (openSpace V) (openSpace U)) :
    param (p.comp (completeMap f)) a = Form.pull (Tensor.chart_fans _) f (param p a) := by
  classical
  apply paths_injective
  rw [← param_spec, ← pre_paths (Tensor.chart_fans _) f, ← param_spec, pre_comp]

theorem local_plot (p : Plot U X) (x : Point U) :
    ∃ (V : Domain I) (i : V.carrier ⊆ U.carrier), x.val ∈ V.carrier ∧
      ∃ q : Morph (openSpace V) X, completeMap q = p.comp (completeMap (includeOpen i)) := by
  obtain ⟨V,i,m,q,h⟩ := Motion.lift_open (unit_local X) (p.comp (unitMap _)) x
  refine ⟨V,i,m,q,(unit_local _).ext (complete_sheaf _) ?_⟩
  apply Morph.ext
  intro A z
  exact (complete_value q z).trans ((congrArg (fun t => t.app z) h).trans
    (congrArg p.app (complete_value (includeOpen i) z).symm))

def internal (h : Fans X) (a : Form X n) : DifferentialForm X n := by
  refine ⟨onPaths a,?_⟩
  intro I _ U p
  apply local_repr
  intro x
  obtain ⟨V,i,m,q,k⟩ := local_plot p x
  refine ⟨V,i,m,Form.pull h q a,?_⟩
  unfold small
  rw [pre_comp,← k,pre_paths h]

theorem param_internal (h : Fans X) (a : Form X n) (p : Morph (openSpace U) X) :
    param (completeMap p) (internal h a) = Form.pull h p a := by
  classical
  exact paths_injective ((param_spec _ _).symm.trans (pre_paths h p a))

end GR.Synthetic.Formal.Forms
