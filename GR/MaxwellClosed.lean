import GR.TwoFormTensor
import GR.Maxwell

/-!
# The homogeneous Maxwell equation

Closedness is the actual exterior derivative equation on path forms.
It is equivalent to the coordinate cyclic sum, hence to the corresponding
covariant identity for every torsion-free connection.
-/
noncomputable section
namespace GR.Synthetic.Form
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] [DecidableEq I] {U : Domain I}

theorem exterior_two (a : Form (openSpace U) 2) (r : Fin 3 → I) :
    Tensor.read (exterior a).val r =
      Synthetic.diff (r 0) (entries a (r 1) (r 2)) +
      Synthetic.diff (r 1) (entries a (r 2) (r 0)) +
      Synthetic.diff (r 2) (entries a (r 0) (r 1)) := by
  rw [read_exterior,Fin.sum_univ_three,entries_read,entries_read,entries_read]
  change (-1 : Functions U)^0 * Synthetic.diff (r 0) (entries a (r 1) (r 2)) +
    (-1)^1 * Synthetic.diff (r 1) (entries a (r 0) (r 2)) +
    (-1)^2 * Synthetic.diff (r 2) (entries a (r 0) (r 1)) = _
  rw [entries_skew a (r 0) (r 2),diff_partial.neg]
  ring

theorem closed_iff (a : Form (openSpace U) 2) :
    exterior a = zero _ 3 ↔ ∀ i j k,
      Synthetic.diff i (entries a j k) + Synthetic.diff j (entries a k i) +
      Synthetic.diff k (entries a i j) = 0 := by
  constructor
  · intro e i j k
    let r : Fin 3 → I := ![i,j,k]
    have h := (exterior_two a r).symm
    rw [e] at h
    exact h
  · intro e
    apply Subtype.ext
    apply (Tensor.basis U (Fin 3)).injective
    funext r
    exact (exterior_two a r).trans (e _ _ _)

theorem covariant_closed (a : Form (openSpace U) 2) {Γ : I → I → I → Functions U}
    (tf : TorsionFree Γ) :
    exterior a = zero _ 3 ↔ ∀ i j k,
      cov2 Synthetic.diff Γ (entries a) i j k + cov2 Synthetic.diff Γ (entries a) j k i +
      cov2 Synthetic.diff Γ (entries a) k i j = 0 :=
  (closed_iff a).trans (maxwell_closed_iff tf (entries_skew a) _).symm

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

theorem closed_iff_charts (a : Form (glued I M) 2) :
    globalD a = zero _ 3 ↔ ∀ q, exterior (chart a q) = zero _ 3 := by
  constructor
  · intro e q
    rw [← chart_d,e]
    rfl
  · intro e
    apply by_chart
    intro q
    rw [chart_d,e]
    rfl

end GR.Synthetic.Form
