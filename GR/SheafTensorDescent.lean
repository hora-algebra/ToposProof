import GR.SheafComponents

/-!
# Classification of tensors on the sheaf of spacetime plots

Every natural map on finite tuples of based paths satisfying the
linearity tests comes from a unique tensor on the chart quotient.
No chart representation of arbitrary sheaf sections is assumed.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {K : Type} [Fintype K] [DecidableEq K]

def atChart (F : Covariant (glued I M) K) (p : M) : Tensor (chartSpace I p) K :=
  restriction F (into I p)

theorem atChart_consistent (F : Covariant (glued I M) K) : Consistent (atChart F) := by
  intro p q
  apply tensor_detect
  intro W z
  exact (restriction_eval F _ (glued_fans I M) W (z.along (leg I p q))).trans
    ((congrArg (coefficient F.val W) (tuple_join z)).trans
      (restriction_eval F _ (glued_fans I M) W (z.along (other I p q))).symm)

def recoverTensor (F : Covariant (glued I M) K) : Tensor (glued I M) K :=
  glueTensor (atChart F) (atChart_consistent F)

theorem recover_eval (F : Covariant (glued I M) K) (W : Test) (z : PathTuple (glued I M) K W.alg) :
    (recoverTensor F).val.val W.alg z = coefficient F.val W z := by
  obtain ⟨p,x,rfl⟩ := tuple_representatives z
  have e := glue_local (atChart F) (atChart_consistent F) p
  exact (congrArg (fun a : Tensor (chartSpace I p) K => a.val.val W.alg x) e).trans
    (restriction_eval F _ (glued_fans I M) W x)

theorem glued_tensor_detect {a b : Tensor (glued I M) K}
    (h : ∀ (W : Test) (z : PathTuple (glued I M) K W.alg),
      a.val.val W.alg z = b.val.val W.alg z) : a = b := by
  apply (tensorDescent I M K).injective
  apply Subtype.ext
  funext p
  exact tensor_detect fun W z => h W (z.along (into I p))

def tensors (I : Type) [Fintype I] [DecidableEq I] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
    (K : Type) [Fintype K] [DecidableEq K] :
    Tensor (glued I M) K ≃ Covariant (glued I M) K where
  toFun := tensorOf
  invFun := recoverTensor
  left_inv a := glued_tensor_detect fun W z => (recover_eval _ W z).trans (tensorOf_read a W z)
  right_inv F := Subtype.ext (coefficient_ext fun W z =>
    (tensorOf_read _ W z).trans (recover_eval F W z))

end GR.Synthetic.Formal
