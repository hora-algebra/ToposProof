import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth local evolution on open subsets of a real Banach space

Local existence and uniqueness are supplied by the Picard–Lindelöf
theorem. Induction on the differentiability order bootstraps every
solution of a smooth autonomous equation to a smooth curve.
-/
noncomputable section
namespace GR.Evolution
open Set Filter
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {J : Set ℝ} {F : E → E} {u v : ℝ → E} {a : ℝ}

def Solves (U : Set E) (F : E → E) (J : Set ℝ) (u : ℝ → E) : Prop :=
  ∀ t ∈ J, u t ∈ U ∧ HasDerivAt u (F (u t)) t

theorem Solves.smooth (h : Solves U F J u) (s : ContDiffOn ℝ ∞ F U) (o : IsOpen J) :
    ContDiffOn ℝ ∞ u J := by
  have d : DifferentiableOn ℝ u J :=
    fun t ht => (h t ht).2.differentiableAt.differentiableWithinAt
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa using d.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_deriv_of_isOpen o).mpr
    exact ⟨d,by simp,((contDiffOn_infty.mp s n).comp ih fun _ ht => (h _ ht).1).congr
      fun t ht => (h t ht).2.deriv⟩

theorem unique_near (s : ContDiffAt ℝ 1 F (u a))
    (h : ∀ᶠ t in 𝓝 a, HasDerivAt u (F (u t)) t)
    (k : ∀ᶠ t in 𝓝 a, HasDerivAt v (F (v t)) t)
    (e : u a = v a) : u =ᶠ[𝓝 a] v := by
  obtain ⟨K,V,hV,l⟩ := s.exists_lipschitzOnWith
  have hu : ∀ᶠ t in 𝓝 a, u t ∈ V := h.self_of_nhds.continuousAt hV
  have hv : ∀ᶠ t in 𝓝 a, v t ∈ V := k.self_of_nhds.continuousAt (e ▸ hV)
  exact ODE_solution_unique_of_eventually (v:=fun _ => F) (s:=fun _ => V)
    (Eventually.of_forall fun _ => l) (h.and hu) (k.and hv) e

theorem Solves.unique_near (h : Solves U F J u) (k : Solves U F J v)
    (s : ContDiffOn ℝ ∞ F U) (o : IsOpen U) (m : J ∈ 𝓝 a) (e : u a = v a) :
    u =ᶠ[𝓝 a] v := by
  have d := s.contDiffAt (o.mem_nhds (h a (mem_of_mem_nhds m)).1)
  exact Evolution.unique_near (d.of_le (by simp)) (eventually_of_mem m fun t ht => (h t ht).2)
    (eventually_of_mem m fun t ht => (k t ht).2) e

theorem local_exists [CompleteSpace E] (s : ContDiffOn ℝ ∞ F U) (o : IsOpen U)
    (a : ℝ) (x : E) (hx : x ∈ U) :
    ∃ ε > 0, ∃ u : ℝ → E, u a = x ∧ Solves U F (Ioo (a-ε) (a+ε)) u ∧
      ContDiffOn ℝ ∞ u (Ioo (a-ε) (a+ε)) := by
  have d : ContDiffAt ℝ 1 F x := (s.contDiffAt (o.mem_nhds hx)).of_le (by simp)
  obtain ⟨u,e,δ,hδ,h⟩ := d.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ a
  have k : ∀ᶠ t in 𝓝 a, HasDerivAt u (F (u t)) t :=
    eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) h
  have m : ∀ᶠ t in 𝓝 a, u t ∈ U :=
    k.self_of_nhds.continuousAt (o.mem_nhds (e ▸ hx))
  obtain ⟨ε,hε,b⟩ := Metric.eventually_nhds_iff_ball.mp (m.and k)
  rw [Real.ball_eq_Ioo] at b
  exact ⟨ε,hε,u,e,b,Solves.smooth b s isOpen_Ioo⟩

end GR.Evolution
