import GR.GluedLimits
import GR.TensorBasis

/-!
# Lifting tuples of infinitesimal paths through a chart

The tuple objects of the chart overlaps are precisely the intersections
of the tuple objects over the glued space.
-/

noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth GR.Smooth.Manifold Fan
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {A : Stage}
  {K : Type} {p q : M}

theorem push_bijective (x : Here I p A) : Function.Bijective (push (into I p) (x:=x)) := by
  constructor
  · intro v w h
    exact Subtype.ext (into_injective p (congrArg Subtype.val h))
  · intro v
    obtain ⟨y,hy,_⟩ := lift_tangent x v.val v.property
    have e : (chartSpace I p).map (reduceBase A) y = x := by
      apply into_injective p
      rw [← (into I p).natural,hy]
      exact v.property
    exact ⟨⟨y,e⟩,Subtype.ext hy⟩

def tangentChart (x : Here I p A) :
    TangentAt (chartSpace I p) x ≃ TangentAt (glued I M) ((into I p).app x) :=
  Equiv.ofBijective _ (push_bijective x)

theorem tuple_representatives (z : PathTuple (glued I M) K A) :
    ∃ (p : M) (s : PathTuple (chartSpace I p) K A), s.along (into I p) = z := by
  obtain ⟨x,v,h⟩ := z
  obtain ⟨p,t,rfl⟩ := representatives x
  let w (i : K) : TangentAt (glued I M) ((into I p).app t) := ⟨v i,h i⟩
  exact ⟨p,.of t (fun i => (tangentChart t).symm (w i)),
    PathTuple.ext rfl fun i => congrArg Subtype.val ((tangentChart t).apply_symm_apply (w i))⟩

theorem tuple_join (z : PathTuple (intersection I p q) K A) :
    (z.along (leg I p q)).along (into I p) = (z.along (other I p q)).along (into I q) :=
  PathTuple.ext (joined z.atPoint) (fun i => joined (z.paths i))

theorem tuple_overlap (x : PathTuple (chartSpace I p) K A)
    (y : PathTuple (chartSpace I q) K A)
    (e : x.along (into I p) = y.along (into I q)) :
    ∃ z : PathTuple (intersection I p q) K A, z.along (leg I p q) = x ∧
      z.along (other I p q) = y := by
  obtain ⟨s,hs,hq⟩ := (same_iff x.atPoint y.atPoint).mp (congrArg PathTuple.atPoint e)
  have ht (k : K) : A.In (common I p q) (fun i => ((x.paths k).val i).fst) := by
    have g : (fun i => ((x.paths k).val i).fst) = s.val :=
      congrArg (fun u => u.val) ((x.based k).trans hs.symm)
    rw [g]
    exact s.property
  let t (k : K) : Pt (common I p q) A.tangent := ⟨(x.paths k).val,Stage.over (ht k)⟩
  have based (k : K) : (intersection I p q).map (reduceBase A) (t k) = s :=
    leg_injective I p q ((x.based k).trans hs.symm)
  let z : PathTuple (intersection I p q) K A := ⟨s,t,based⟩
  refine ⟨z,PathTuple.ext hs (fun _ => rfl),PathTuple.ext hq (fun i => ?_)⟩
  apply into_injective q
  exact (joined (t i)).symm.trans (congrArg (fun r => r.paths i) e)

end GR.Synthetic.Spacetime
