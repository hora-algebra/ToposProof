import GR.IntrinsicEinstein

/-!
# Invariance of the traces under local changes of presentation

Only the bijection on each tangent fibre is used. The map on points
need not be invertible, or even surjective.
-/
noncomputable section
namespace GR.Synthetic
open Fan
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage} {x : X.obj A}
  {f : Morph X Y} {I : Type}

def Frame.back (F : Frame (X:=Y) (f.app x) I) (hy : Fans Y) (e : Etale f) :
    Frame (X:=X) x I where
  basis := (Equiv.ofBijective _ (e x)).trans F.basis
  linear {L} _ h c w i := by
    change F.basis (push f (combine h c w)) i = ∑ j, c j * F.basis (push f (w j)) i
    rw [Fan.linear h (hy A L), F.linear]

theorem HasTrace.through (hy : Fans Y) (e : Etale f)
    {L : TangentAt X x → TangentAt X x} {R : TangentAt Y (f.app x) → TangentAt Y (f.app x)}
    {a : A.ring} (h : HasTrace L a) (eq : ∀ w, push f (L w) = R (push f w)) :
    HasTrace R a := by
  intro I _ _ F
  let E := F.back hy e
  apply Eq.trans _ (h I E)
  apply Finset.sum_congr rfl
  intro i _
  change _ = F.basis (push f (L (E.basisVector i))) i
  have u : push f (E.basisVector i) = F.basisVector i :=
    (Equiv.ofBijective _ (e x)).apply_symm_apply (F.basisVector i)
  rw [eq,u]

theorem Contraction.natural (hy : Fans Y) (fr : Framed Y) (e : Etale f)
    {g : Bilinear X} {k : MetricTensor Y} (iso : Isometry f g k.val)
    {r : Bilinear X} {s : Bilinear Y} (matchT : Isometry f r s)
    {t : Scalar X} {u : Scalar Y} (h : Contraction g r t) (j : Contraction k.val s u)
    (x : X.obj A) : u.val A (f.app x) = t.val A x := by
  obtain ⟨L,hl,tl⟩ := h A x
  obtain ⟨R,hr,tr⟩ := j A (f.app x)
  refine HasTrace.unique fr tr (tl.through hy e ?_)
  intro w
  apply separates k fr
  intro z
  obtain ⟨v,rfl⟩ := (e x).surjective z
  have sym := (k.property A (f.app x)).1
  rw [sym, iso, hl, sym, hr, matchT]

namespace Spacetime
open scoped ContDiff Manifold
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace (J → ℝ) N]
  [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  (g : MetricTensor (glued I M)) (k : MetricTensor (glued J N))
  (f : Morph (glued I M) (glued J N)) (e : Etale f) (iso : Isometry f g.val k.val)

include e iso in
theorem ricci_isometry : Isometry f (ricciPaths g) (ricciPaths k) := by
  intro A x v w
  exact HasTrace.unique (frames J N) (ricci_trace k _ _)
    ((ricci_trace g v w).through (glued_fans J N) e (fun a => riemann_isometry g k f e iso a w v))

include e iso in
theorem scalar_isometry (x : (glued I M).obj A) :
    (scalarPaths k).val A (f.app x) = (scalarPaths g).val A x :=
  Contraction.natural (glued_fans J N) (frames J N) e iso
    (ricci_isometry g k f e iso) (scalar_contraction g) (scalar_contraction k) x

end Spacetime
end GR.Synthetic
