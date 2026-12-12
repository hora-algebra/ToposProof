import GR.ExteriorDerivative

/-!
# Exterior differentiation across changes of chart

Glue the derivatives of the individual chart forms using naturality on
the overlaps. This construction also describes the derivative pulled
back to every parametrization into the original chart quotient.
-/
noncomputable section
namespace GR.Synthetic.Form
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
universe u
variable {I J : Type} [Fintype I] [Fintype J] {U : Domain J} {n : ℕ}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def chart (a : Form (glued I M) n) (p : M) : Form (chartSpace I p) n :=
  pull (glued_fans I M) (into I p) a

theorem by_chart {a b : Form (glued I M) n}
    (h : ∀ p, chart a p = chart b p) : a = b := by
  apply Subtype.ext
  apply (tensorDescent I M (Fin n)).injective
  exact Subtype.ext (funext fun p => congrArg Subtype.val (h p))

def Matching (a : ∀ p : M, Form (chartSpace I p) n) : Prop :=
  ∀ p q, pull (Tensor.chart_fans _) (leg I p q) (a p) =
    pull (Tensor.chart_fans _) (other I p q) (a q)

theorem chart_match (a : Form (glued I M) n) : Matching (chart a) :=
  fun p q => Subtype.ext (local_consistent a.val p q)

variable (a : ∀ p : M, Form (chartSpace I p) n) (h : Matching a)

theorem Matching.consistent (h : Matching a) : Consistent (fun p => (a p).val) :=
  fun p q => congrArg Subtype.val (h p q)

def glue (h : Matching a) : Form (glued I M) n := by
  let f := fun p => (a p).val
  let e := Matching.consistent a h
  refine ⟨glueTensor f e, ?_⟩
  intro A z i j same ne
  obtain ⟨p,s,rfl⟩ := tuple_representatives z
  have k := congrArg (fun t : Tensor (chartSpace I p) (Fin n) => t.val.val A s)
    (glue_local f e p)
  exact k.trans ((a p).property s (into_injective p same) ne)

theorem chart_glue (p : M) : chart (glue a h) p = a p :=
  Subtype.ext (glue_local _ (Matching.consistent a h) p)

variable [DecidableEq I]

theorem chart_d_match (b : Form (glued I M) n) :
    Matching (fun p => exterior (chart b p)) := by
  intro p q
  rw [← d_pull,← d_pull,chart_match b p q]

def globalD (b : Form (glued I M) n) : Form (glued I M) (n+1) :=
  glue (fun p => exterior (chart b p)) (chart_d_match b)

theorem chart_d (b : Form (glued I M) n) (p : M) :
    chart (globalD b) p = exterior (chart b p) := chart_glue _ _ _

theorem global_d_d (b : Form (glued I M) n) :
    globalD (globalD b) = zero (glued I M) (n+2) := by
  apply by_chart
  intro p
  rw [chart_d,chart_d,d_d]
  rfl

theorem d_param [DecidableEq J] (b : Form (glued I M) n)
    (f : Morph (openSpace U) (glued I M)) :
    pull (glued_fans I M) f (globalD b) = exterior (pull (glued_fans I M) f b) := by
  obtain ⟨p,g,rfl⟩ := probe_chart f
  change pull (Tensor.chart_fans _) g (chart (globalD b) p) =
    exterior (pull (Tensor.chart_fans _) g (chart b p))
  rw [chart_d, d_pull]

end GR.Synthetic.Form
