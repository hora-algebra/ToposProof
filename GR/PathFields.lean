import GR.VectorField
import GR.AtlasConnection

/-!
# Tangent sections, natural Lie brackets and frame matching

For smooth chart objects, relatedness by the actual tangent map is
equivalent to intertwining scalar actions. When the differential is
invertible this characterizes restriction of a vector field uniquely.
-/

noncomputable section
namespace GR.Synthetic.VectorField
open GR.Smooth GR.LocalFields TrivSqZeroExt
open scoped DualNumber

universe u
variable {X : Space.{u}} {I J : Type} [Fintype I] [Fintype J]
  {U : Domain I} {V : Domain J}

theorem related_iff (v : VectorField X) (w : VectorField (openSpace V))
    (F : Morph X (openSpace V)) : v.Related w F ↔
    ∀ f, v.operate (restrict F f) = restrict F (w.operate f) := by
  refine ⟨fun h f => v.natural h f, ?_⟩
  intro h A x
  apply Subtype.ext
  funext j
  apply TrivSqZeroExt.ext
  · have e : (openSpace V).map (reduceBase A) (F.app (v.sectionMap.app x)) =
        (openSpace V).map (reduceBase A) (w.sectionMap.app (F.app x)) := by
      rw [F.natural]
      change F.app ((T.projection X).app (v.sectionMap.app x)) =
        (T.projection (openSpace V)).app (w.sectionMap.app (F.app x))
      rw [v.foot, w.foot]
    exact congrArg (fun y => y.val j) e
  · let f := smoothEquiv V (coord V j)
    have e := congrArg (character (X:=X) x) (h f)
    have c (z : Pt V A.tangent) : f.val A.tangent z = z.val j :=
      A.tangent.projections z.property j
    change (f.val A.tangent (F.app (v.sectionMap.app x))).snd =
      (f.val A.tangent (w.sectionMap.app (F.app x))).snd at e
    rw [c, c] at e
    exact e

variable [DecidableEq I] [DecidableEq J]

def lie (u v : VectorField (openSpace U)) : VectorField (openSpace U) :=
  (components U).symm (bracket diff (components U u) (components U v))

theorem operate_lie (u v : VectorField (openSpace U)) (f : Functions U) :
    (lie u v).operate f = u.operate (v.operate f) - v.operate (u.operate f) := by
  simp only [lie, directional, coordinates u, coordinates v]
  exact commutator _ _ diff_partial _

theorem lie_related {u v : VectorField (openSpace U)} {s t : VectorField (openSpace V)}
    {F : Morph (openSpace U) (openSpace V)} (h : u.Related s F) (k : v.Related t F) :
    (lie u v).Related (lie s t) F := by
  apply (related_iff _ _ _).mpr
  intro f
  rw [operate_lie, operate_lie, u.natural h, v.natural k, u.natural h, v.natural k, map_sub]


variable {W : Domain I}
  (r : Restriction (patch U) (patch W)) (F : Morph (openSpace W) (openSpace U))
  (hf : r.f = restrict F)

def pull (v : VectorField (openSpace U)) : VectorField (openSpace W) :=
  (components W).symm (r.vec (components U v))

include hf in
theorem pull_related (v : VectorField (openSpace U)) : (pull r v).Related v F := by
  apply (related_iff _ _ _).mpr
  intro f
  rw [pull, directional, coordinates v, ← hf]
  exact r.direction _ _

include hf in
theorem pull_unique (v : VectorField (openSpace U)) (z : VectorField (openSpace W))
    (h : z.Related v F) : z = pull r v := by
  have sum (i : I) :
      (∑ j, r.J i j * components W z j) = r.f (components U v i) := by
    have e := z.natural h (smoothEquiv U (coord U i))
    rw [component_operate, coordinates, ← hf] at e
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = components W z j * (patch W).d j _
    rw [r.chart.chain, mul_comm]
    change _ = components W z j * (∑ a, r.J a j * r.f (diff a (smoothEquiv U (coord U i))))
    simp [diff_eq, d_coord, apply_ite (smoothEquiv U), apply_ite r.f]
  apply (components W).injective
  rw [pull, Equiv.apply_symm_apply]
  funext i
  simp only [Restriction.vec, ← sum, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, r.chart.kj]
  simp

include hf in
theorem pull_iff (v : VectorField (openSpace U)) (z : VectorField (openSpace W)) :
    z.Related v F ↔ z = pull r v :=
  ⟨pull_unique r F hf v z, fun e => e.symm ▸ pull_related r F hf v⟩

end GR.Synthetic.VectorField
