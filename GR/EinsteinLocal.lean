import GR.EtaleEinstein
import GR.RealStage

/-!
# Einstein's equation is local on a cover of ordinary points

A test domain need not contain a lift of every generalized point of the
target. For smooth spacetime targets it suffices that the family covers
the real points, provided every test map induces tangent bijections at all
stages. This distinction matters for charts covering a parameter domain.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.PerfectPairing
open scoped ContDiff Manifold
universe u v w
variable {I : Type} [Fintype I] [DecidableEq I]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def BalancedAt {X : Space.{u}} {A : Stage} (r g s : Bilinear X) (a b : Scalar X)
    (x : X.obj A) : Prop :=
  ∀ v w : TangentAt X x, r.value v w + a.val A x * g.value v w = b.val A x * s.value v w

namespace Spacetime

theorem body_balance (r g s : Bilinear (glued I M)) (a b : Scalar (glued I M)) :
    Balance r g s a b ↔ ∀ x : (glued I M).obj body, BalancedAt r g s a b x := by
  refine ⟨fun h x => h body x,fun h => (balance_iff _ _ _ _ _).mpr ?_⟩
  intro p i j
  apply body_detects (U:=GR.Smooth.Manifold.patch I p)
  intro z
  let F := localFrame (p:=p) z
  have v := h ((into I p).app z) (F.basisVector i) (F.basisVector j)
  have e (t : Bilinear (glued I M)) :
      t.value (F.basisVector i) (F.basisVector j) = atMatrix t z i j := by
    rw [local_gram]
    change gram _ (F.basis (F.basis.symm _)) (F.basis (F.basis.symm _)) = _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,components]
  rw [e r,e g,e s] at v
  exact v

variable {X : Space.{v}} {f : Morph X (glued I M)}
  (g : MetricTensor (glued I M)) (Λ κ : Scalar (glued I M)) (S : Bilinear (glued I M))

theorem einstein_at_image (hx : Fans X) (e : Etale f) {k : MetricTensor X}
    (iso : Isometry f k.val g.val)
    (h : Einstein k (restrict f Λ) (restrict f κ) (Tensor.pull (glued_fans I M) f S))
    {A : Stage} (x : X.obj A) :
    BalancedAt (ricciPaths g) g.val S (Λ - half _ * scalarPaths g) κ (f.app x) := by
  obtain ⟨d,b⟩ := h
  have eq : d = e.data hx (glued_fans I M) iso (intrinsicData g) :=
    IntrinsicData.unique (e.frames (glued_fans I M) (frames I M)) (e.squares (squares I M)) _ _
  subst d
  intro v w
  obtain ⟨y,rfl⟩ := (e x).surjective v
  obtain ⟨z,rfl⟩ := (e x).surjective w
  rw [pull_isometry (glued_fans I M) f (ricciPaths g),iso,pull_isometry (glued_fans I M) f S]
  exact b A x y z

theorem einstein_local {P : Type w} (U : P → Space.{v})
    (hU : ∀ p, Fans (U p)) (ι : ∀ p, Morph (U p) (glued I M)) (e : ∀ p, Etale (ι p))
    (cover : ∀ y : (glued I M).obj body, ∃ (p : P) (x : (U p).obj body), (ι p).app x = y) :
    Einstein g Λ κ S ↔ ∀ p, Einstein (Etale.metric (e p) (hU p) (glued_fans I M) g)
      (restrict (ι p) Λ) (restrict (ι p) κ) (Tensor.pull (glued_fans I M) (ι p) S) := by
  refine ⟨fun h p => h.pull (hU p) (glued_fans I M) (e p),fun h => ?_⟩
  apply (intrinsic_iff g Λ κ S).mpr
  apply (body_balance _ _ _ _ _).mpr
  intro y
  obtain ⟨p,x,rfl⟩ := cover y
  exact einstein_at_image g Λ κ S (hU p) (e p)
    (pull_isometry (glued_fans I M) _ g.val) (h p) x

end Spacetime
end GR.Synthetic
