import GR.IntrinsicEinstein
import GR.MetricDescent

/-!
# Curvature on a single open spacetime

Read the trace of a transport experiment in the coordinate frame. This
version accepts an arbitrary smooth open, also when it has no point in
some chosen global manifold atlas.
-/
noncomputable section
namespace GR.Synthetic.Patch
open GR.Smooth Fan PerfectPairing
variable {I : Type} [Fintype I] [DecidableEq I] {U : Domain I} {A : Stage}

def pair (g : I → I → Functions U) : Bilinear (openSpace U) :=
  (Tensor.matrix U).symm g

theorem matrix_pair (g : I → I → Functions U) : Tensor.matrix U (pair g) = g :=
  (Tensor.matrix U).apply_symm_apply g

theorem value (g : I → I → Functions U) (x : Pt U A)
    (v w : TangentAt (openSpace U) x) :
    (pair g).value v w = gram (fun i j => Grid.read x (g i j)) (coords x v) (coords x w) := by
  rw [Bilinear.components, matrix_pair]
  rfl

theorem entry (g : I → I → Functions U) (x : Pt U A) (i j : I) :
    (pair g).value ((coords x).symm (axis i)) ((coords x).symm (axis j)) =
      Grid.read x (g i j) := by
  rw [value, Equiv.apply_symm_apply, Equiv.apply_symm_apply, components]

omit [DecidableEq I] in
private theorem diagonal {R : Type*} [CommRing R] (T : I → I → I → I → R) (v w : I → R) :
    (∑ i, ∑ l, w l * (∑ j, T i j i l * v j)) = gram (ricci T) v w := by
  simp only [gram,ricci,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem measured (Γ : I → I → I → Functions U) (g : Bilinear (openSpace U))
    (co : (Grid.connect Γ).Compatible g) :
    (Grid.connect Γ).Ricci (Grid.complete Γ) g (pair (ricci (curvature diff Γ))) := by
  intro A x v w
  refine ⟨_,fun a => Grid.measures Γ g co a w v,?_⟩
  let P (i k : I) := ∑ l, coords x w l * (∑ j, Grid.readR Γ x i j k l * coords x v j)
  have eq : (fun i j => Grid.read x (ricci (curvature diff Γ) i j)) =
      ricci (Grid.readR Γ x) := by
    funext i j
    simp only [Grid.readR, loopR_eq, ricci, map_sum]
  rw [value,eq,← diagonal]
  apply (chartFrame x).trace_matrix (Tensor.chart_fans U) _ P
  intro a i
  change coords x ((coords x).symm (Grid.curvatureVector Γ a w v)) i =
    ∑ k, coords x a k * P i k
  rw [Equiv.apply_symm_apply,Grid.applyR_chart]
  simp only [P, Grid.applyR, Finset.mul_sum, mul_assoc]

variable {g h : I → I → Functions U} (m : Metric g h)

def metric : MetricTensor (openSpace U) :=
  ⟨pair g,(perfect_iff _).mpr ⟨h, by rw [matrix_pair]; exact m⟩⟩

theorem contraction (r : I → I → Functions U) :
    Contraction (metric m).val (pair r) (trace h r) := by
  intro A x
  change ∃ L : TangentAt (openSpace U) x → TangentAt (openSpace U) x,
    (∀ v w, (pair g).value v (L w) = (pair r).value v w) ∧ HasTrace L (Grid.read x (trace h r))
  simp only [trace,map_sum,map_mul]
  exact (chartFrame x).contract (Tensor.chart_fans U) _ _ _ _ _
    (PerfectPairing.map m (Grid.read x)) (value g x) (value r x)

end GR.Synthetic.Patch
