import GR.MeasuredCurvature
import GR.PathContraction

/-!
# Ricci as the trace of the observed endomorphism

All test frames are allowed. The endomorphism sends a to the curvature
vector measured across a square with sides a and w, acting on v.
-/
noncomputable section
namespace GR.Synthetic
open Fan PerfectPairing
open scoped ContDiff Manifold
universe u
variable {X : Space.{u}} {A : Stage}

theorem Bilinear.ext {g r : Bilinear X}
    (h : ∀ (A : Stage) (x : X.obj A) (v w : TangentAt X x), g.value v w = r.value v w) :
    g = r := by
  apply Subtype.ext
  apply Subtype.ext
  funext A z
  have e : PathTuple.of z.atPoint (Tensor.two (z.vec true) (z.vec false)) = z := by
    refine PathTuple.ext ?_ ?_
    · rfl
    intro i
    cases i <;> rfl
  exact (congrArg (g.val.val A) e.symm).trans
    ((h _ _ (z.vec true) (z.vec false)).trans (congrArg (r.val.val A) e))

namespace Connector
variable (K : Connector X) (h : K.Complete) (g : Bilinear X)

def Ricci (r : Bilinear X) : Prop :=
  ∀ (A : Stage) (x : X.obj A) (v w : TangentAt X x),
    ∃ L : TangentAt X x → TangentAt X x,
      (∀ a, K.Measures h g a w v (L a)) ∧ HasTrace L (r.value v w)

theorem ricci_unique (sep : Separates g) (sq : HasSquares X) (fr : Framed X)
    {r t : Bilinear X} (hr : K.Ricci h g r) (ht : K.Ricci h g t) : r = t := by
  apply Bilinear.ext
  intro A x v w
  obtain ⟨L,hL,e⟩ := hr A x v w
  obtain ⟨K',hK,f⟩ := ht A x v w
  have eq : L = K' := funext fun a => K.measures_unique h g sep sq (hL a) (hK a)
  subst K'
  exact HasTrace.unique fr e f

end Connector

namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I] {U : Smooth.Domain I}
  (Γ : I → I → I → Functions U)
def readR (z : Pt U A) (i j k l : I) := read z (loopR diff_partial Γ i j k l)
def applyR (z : Pt U A) (a b r : I → A.ring) (i : I) :=
  ∑ k, ∑ l, a k * b l * (∑ j, readR Γ z i j k l * r j)
theorem applyR_chart (x : Pt U A) (a b r : TangentAt (openSpace U) x) :
    curvatureVector Γ a b r =
      applyR Γ x (coords x a) (coords x b) (coords x r) := by
  unfold curvatureVector applyR readR
  rfl
end Grid

namespace Spacetime
open GR.Smooth GR.Smooth.Manifold
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (g : MetricTensor (glued I M)) {p : M}

abbrev RAt (z : Here I p A) := Grid.readR ((fromPaths g).gamma p) z

omit [Fintype I] [DecidableEq I] in
private theorem transform {α β R : Type*} (E : α ≃ (I → R)) (F : β ≃ (I → R))
    (P : α → β) (onto : Function.Surjective P) (h : ∀ u, F (P u) = E u)
    (L : β → β → β → β) (C : (I → R) → (I → R) → (I → R) → I → R)
    (k : ∀ a b r, L (P a) (P b) (P r) = P (E.symm (C (E a) (E b) (E r))))
    (a b r : β) : F (L a b r) = C (F a) (F b) (F r) := by
  obtain ⟨v,rfl⟩ := onto a
  obtain ⟨w,rfl⟩ := onto b
  obtain ⟨t,rfl⟩ := onto r
  rw [k,h,h,h,h,Equiv.apply_symm_apply]

theorem frame_riemann (z : Here I p A)
    (a b r : TangentAt (glued I M) ((into I p).app z)) (i : I) :
    let F := localFrame z
    F.basis (riemann g a b r) i = ∑ k, ∑ l, F.basis a k * F.basis b l *
      (∑ j, RAt g z i j k l * F.basis r j) := by
  intro F
  have e (u : TangentAt (chartSpace I p) z) : F.basis (push (into I p) u) = coords z u :=
    congrArg (coords z) ((tangentChart z).symm_apply_apply u)
  have k := transform (coords z) F.basis (push (into I p)) (push_bijective z).surjective
    e (riemann g) (Grid.applyR ((fromPaths g).gamma p) z) (fun v w t => (riemann_chart g v w t).trans
      (congrArg (fun y => push (into I p) ((coords z).symm y)) (Grid.applyR_chart _ z v w t))) a b r
  exact congrFun k i

theorem ricci_matrix (z : Here I p A) : atMatrix (ricciPaths g) z = ricci (RAt g z) := by
  funext i j
  unfold atMatrix
  rw [ricci_loop]
  let f : ((atlas I M).patch p).ring →+* A.ring := Grid.read z
  have hh : (fromPaths g).holonomyTensor p = loopR diff_partial ((fromPaths g).gamma p) := rfl
  unfold RAt Grid.readR
  rw [← hh]
  exact map_sum f (fun k => (fromPaths g).holonomyTensor p k i k j) Finset.univ

omit [DecidableEq I] in
private theorem diagonal {R : Type*} [CommRing R] (T : I → I → I → I → R) (v w : I → R) :
    (∑ i, ∑ l, w l * (∑ j, T i j i l * v j)) = gram (ricci T) v w := by
  simp only [gram,ricci,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ricci_trace {x : (glued I M).obj A} (v w : TangentAt (glued I M) x) :
    HasTrace (fun a => riemann g a w v) ((ricciPaths g).value v w) := by
  obtain ⟨p,z,rfl⟩ := representatives x
  let F := localFrame z
  let P (i k : I) := ∑ l, F.basis w l * (∑ j, RAt g z i j k l * F.basis v j)
  have e : (ricciPaths g).value v w = ∑ i, P i i := by
    rw [local_gram,ricci_matrix]
    exact (diagonal _ _ _).symm
  rw [e]
  apply F.trace_matrix (glued_fans I M) _ P
  intro a i
  rw [frame_riemann]
  simp only [P, F, Finset.mul_sum, mul_assoc]

theorem ricci_measured :
    (connection g).Ricci (horizontal_exists g) g.val (ricciPaths g) :=
  fun _ _ v w => ⟨fun a => riemann g a w v,fun a => measured g a w v,ricci_trace g v w⟩

end Spacetime
end GR.Synthetic
