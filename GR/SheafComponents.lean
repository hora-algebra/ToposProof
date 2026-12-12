import GR.SheafTensor

/-!
# Component recovery from tests on a chart

A sheaf tensor pulls back along any smooth parametrization of the
original space. Evaluate on the generic coordinate paths. These
components reconstruct every coefficient on the formal tests and
are the only ordinary tensor components with this property.
-/
noncomputable section
namespace GR.Synthetic.Formal
open Fan GR.Smooth
universe u
variable {X : Space.{u}} {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {U : Domain I} (F : Covariant X K) (f : Morph (openSpace U) X)

def chartCoefficient (i : K → I) : Functions U :=
  smoothEquiv U (coefficient F.val (basic U)
    (((Tensor.standard U i).app (genericPoint U)).along f))

theorem chartCoefficient_at (i : K → I) (W : Test) (x : Pt U W.alg) :
    (chartCoefficient F f i).val W.alg x =
      coefficient F.val W (((Tensor.standard U i).app x).along f) := by
  let z := ((Tensor.standard U i).app (genericPoint U)).along f
  refine (coefficient_map F.val (basic U) W (classify x.property) z).trans ?_
  have h := ((tupleMap K f).comp (Tensor.standard U i)).natural (classify x.property)
    (genericPoint U)
  rw [reindex_generic] at h
  exact congrArg (coefficient F.val W) h

def restriction : Tensor (openSpace U) K := Tensor.assemble (chartCoefficient F f)

theorem restriction_eval (h : Fans X) (W : Test) (z : PathTuple (openSpace U) K W.alg) :
    (restriction F f).val.val W.alg z = coefficient F.val W (z.along f) := by
  let a := fun i => toTangent z.atPoint (axis i)
  have e (k : K) : combine (h W.alg I) (Tensor.velocity z k) (fun i => push f (a i)) =
      push f (z.vec k) := by
    rw [← Fan.linear (chart_limits U _) (h W.alg I) f]
    apply congrArg (push f)
    apply (coords z.atPoint).injective
    funext i
    rw [combine_coords]
    change (∑ j, Tensor.velocity z k j * axis j i) = Tensor.velocity z k i
    simp [axis]
  have b := F.property W (h W.alg I) (f.app z.atPoint) (Tensor.velocity z)
    (fun _ i => push f (a i))
  simp only [e] at b
  change (∑ i : K → I, (∏ k, Tensor.velocity z k (i k)) *
    (chartCoefficient F f i).val W.alg z.atPoint) = _
  simp only [chartCoefficient_at]
  exact b.symm

theorem tensor_detect {a b : Tensor (openSpace U) K}
    (e : ∀ (W : Test) (z : PathTuple (openSpace U) K W.alg),
      a.val.val W.alg z = b.val.val W.alg z) : a = b := by
  apply (Tensor.basis U K).injective
  funext i
  apply (smoothEquiv U).symm.injective
  exact e (basic U) ((Tensor.standard U i).app (genericPoint U))

theorem restriction_unique (h : Fans X) (a : Tensor (openSpace U) K)
    (e : ∀ (W : Test) (z : PathTuple (openSpace U) K W.alg),
      a.val.val W.alg z = coefficient F.val W (z.along f)) :
    a = restriction F f :=
  tensor_detect fun W z => (e W z).trans (restriction_eval F f h W z).symm

end GR.Synthetic.Formal
