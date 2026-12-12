import GR.MaxwellPaths
import GR.FormLinearity

/-!
# Gauge invariance for potentials

For a global one-form A the field strength dA is closed. Adding dχ
to the potential changes neither the field strength nor the stress.
This does not require a primitive for every closed form.
-/
noncomputable section
namespace GR.Synthetic.Form
open Spacetime
open scoped ContDiff Manifold
universe u
variable {X : Space.{u}} {n : ℕ}

theorem plus_zero (a : Form X n) : plus a (zero _ n) = a := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext A z
  exact add_zero (a.val.val.val A z)

variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

theorem global_d_plus (a b : Form (glued I M) n) :
    globalD (plus a b) = plus (globalD a) (globalD b) := by
  apply by_chart
  intro q
  change chart _ q = plus (chart (globalD a) q) (chart (globalD b) q)
  rw [chart_d,chart_d,chart_d]
  exact d_plus (chart a q) (chart b q)

variable (a : Form (glued I M) 1) (χ : Form (glued I M) 0)

theorem gauge_field : globalD (plus a (globalD χ)) = globalD a := by
  rw [global_d_plus,global_d_d,plus_zero]

theorem gauge_stress (g : MetricTensor (glued I M)) :
    electromagnetic g (globalD (plus a (globalD χ))) = electromagnetic g (globalD a) := by
  rw [gauge_field]

theorem potential_free (g : MetricTensor (glued I M)) :
    SourceFree g (globalD a) ↔ Conserved g (pairing (globalD a)) :=
  and_iff_right (global_d_d a)

end GR.Synthetic.Form
