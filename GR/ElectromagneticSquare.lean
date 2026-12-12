import GR.MaxwellPaths

/-!
# The electromagnetic quadratic tensor measured with paths

Raise the covector F(v,−) using the perfect metric at a generalized
point. Evaluate F once more on the raised argument. This construction
determines a unique global pairing.
-/
noncomputable section
namespace GR
open PerfectPairing
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] {g h : I → I → R}

omit [DecidableEq I] in
theorem insert_value (F : I → I → R) (v w : I → R) : gram F v w = form (insertField F v) w := by
  simp only [gram,form,insertField,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem raised_field (m : Metric g h) (F : I → I → R) (v w : I → R) :
    gram g w (lower h (insertField F v)) = gram F v w := by
  have e : lower g (lower h (insertField F v)) = insertField F v := funext (lower_raise m _)
  rw [contraction,e,insert_value]

omit [DecidableEq I] in
theorem quadratic_field (h F : I → I → R) (v w : I → R) :
    gram (maxwellSq h F) v w = gram F v (lower h (insertField F w)) := by
  rw [maxwellSq_pair,insert_value]
  simp only [cotangentPair,form,lower,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace Synthetic
open Fan
open scoped ContDiff Manifold
universe u
variable {X : Space.{u}}

def FieldSquare (g F Q : Bilinear X) : Prop :=
  ∀ (A : Stage) (x : X.obj A), ∃ L : TangentAt X x → TangentAt X x,
    (∀ v w, g.value w (L v) = F.value v w) ∧
    (∀ v w, Q.value v w = F.value v (L w))

theorem FieldSquare.unique {g : MetricTensor X} (frame : Framed X)
    {F Q S : Bilinear X} (a : FieldSquare g.val F Q) (b : FieldSquare g.val F S) : Q = S := by
  apply Bilinear.ext
  intro A x v w
  obtain ⟨L,e,r⟩ := a A x
  obtain ⟨N,d,t⟩ := b A x
  have eq : L w = N w := by
    apply separates g frame
    intro z
    rw [(g.property A x).1,e,(g.property A x).1 (N w),d]
  rw [r,t,eq]

namespace Spacetime
variable {J : Type} [Fintype J] [DecidableEq J] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (J → ℝ) M] [IsManifold 𝓘(ℝ, J → ℝ) ∞ M]
  (g : MetricTensor (glued J M)) (F : Bilinear (glued J M))

def squareTensor : (atlas J M).Tensor :=
  ⟨fun p => maxwellSq ((fromPaths g).h p) ((bilinear J M F).val p), by
    intro a
    rw [← maxwellSq_chart ((atlas J M).left a).chart,
      ← maxwellSq_chart ((atlas J M).right a).chart,
      (fromPaths g).inverse_match,(bilinear J M F).property]⟩

def fieldSquare : Bilinear (glued J M) := (bilinear J M).symm (squareTensor g F)

theorem field_square : FieldSquare g.val F (fieldSquare g F) := by
  intro A x
  obtain ⟨q,z,rfl⟩ := representatives x
  let E := (localFrame z).basis
  let H := inverseAt g z
  let B := atMatrix F z
  let L := fun v => E.symm (lower H (insertField B (E v)))
  have e (v) : E (L v) = lower H (insertField B (E v)) := E.apply_symm_apply _
  have val : atMatrix (fieldSquare g F) z = maxwellSq H B := by
    funext i j
    rw [atMatrix,fieldSquare,Equiv.apply_symm_apply]
    let f : ((atlas J M).patch q).ring →+* A.ring := Grid.read z
    exact maxwellSq_map f ((fromPaths g).h q) ((bilinear J M F).val q) i j
  refine ⟨L,?_,?_⟩
  · intro v w
    rw [local_gram,local_gram,e]
    exact raised_field (inverse_law g z) _ _ _
  · intro v w
    rw [local_gram,local_gram,val,e]
    exact quadratic_field _ _ _ _

end Spacetime
end Synthetic
end GR
