import GR.OpenEtale

/-!
# Recovering the manifold and detecting maps with smooth open source

Real points of the glued object are canonically identified with points
of the original manifold. For a map from a represented smooth open into
that object, its values at ordinary points determine the entire map.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth GR.Smooth.Manifold
open scoped ContDiff _root_.Manifold
universe u

def ProbeSeparated (X : Space.{u}) : Prop :=
  ∀ {I : Type} [Fintype I] {U : Domain I} {f g : Morph (openSpace U) X},
    (∀ x : Point U, f.app (bodyPoint x) = g.app (bodyPoint x)) → f = g

namespace Spacetime
variable {I J : Type} [Fintype I] [Fintype J]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {p q : M} {W : Domain J}

def forget (x : (glued I M).obj body) : M :=
  Quotient.lift (fun z => (localChart I z.1).symm z.2.val) (by
    intro z w h
    exact Same.reduced (x:=z.2) (y:=w.2) h (RingHom.id ℝ) rfl) x

theorem forget_at (x : Here I p body) :
    forget ((into I p).app x) = (localChart I p).symm x.val := rfl

theorem forget_injective : Function.Injective (forget (I:=I) (M:=M)) := by
  intro x y e
  obtain ⟨p,z,rfl⟩ := representatives x
  obtain ⟨q,w,rfl⟩ := representatives y
  rw [forget_at,forget_at] at e
  have hz : z.val ∈ (Smooth.Manifold.patch I p).carrier := (realPoint z).property
  have hw : w.val ∈ (Smooth.Manifold.patch I q).carrier := (realPoint w).property
  have k : z.val ∈ (common I p q).carrier :=
    ⟨hz,show (localChart I p).symm z.val ∈ (localChart I q).source by
      rw [e]; exact (localChart I q).map_target hw⟩
  let v : Point (common I p q) := ⟨z.val,k⟩
  apply (same_iff _ _).mpr
  refine ⟨bodyPoint v,rfl,?_⟩
  rw [other,body_map]
  apply Subtype.ext
  change localChart I q ((localChart I p).symm z.val) = w.val
  rw [e,(localChart I q).right_inv hw]

variable (I M) in
def points : (glued I M).obj body ≃ M where
  toFun := forget
  invFun p := (into I p).app (bodyPoint
    ⟨localChart I p p,(localChart I p).map_source (mem_chart_source _ _)⟩)
  left_inv x := forget_injective ((localChart I (forget x)).left_inv (mem_chart_source _ _))
  right_inv p := (localChart I p).left_inv (mem_chart_source _ _)

theorem point_in_chart (y : (glued I M).obj body) (hy : forget y ∈ (localChart I p).source) :
    (into I p).app (bodyPoint
      ⟨localChart I p (forget y),(localChart I p).map_source hy⟩) = y :=
  forget_injective ((localChart I p).left_inv hy)

theorem probe_chart (f : Morph (openSpace W) (glued I M)) :
    ∃ (p : M) (c : Morph (openSpace W) (chartSpace I p)), (into I p).comp c = f := by
  obtain ⟨p,x,h⟩ := representatives (f.app (genericPoint W))
  let E := sections W (chartSpace I p)
  refine ⟨p,E.symm x,(sections W (glued I M)).injective ?_⟩
  exact (congrArg (into I p).app (E.apply_symm_apply x)).trans h

variable (I M) in
theorem probe_separated : ProbeSeparated (glued I M) := by
  intro J _ W f g h
  obtain ⟨p,c,rfl⟩ := probe_chart f
  obtain ⟨q,d,rfl⟩ := probe_chart g
  obtain ⟨F,rfl⟩ := full c
  have on (x : Point W) : F.fn x.val ∈ (common I p q).carrier := by
    have e := congrArg forget (h x)
    change forget ((into I p).app ((realizeMap F).app (bodyPoint x))) =
      forget ((into I q).app (d.app (bodyPoint x))) at e
    rw [body_map,forget_at,forget_at] at e
    refine ⟨F.into x.property,?_⟩
    change (localChart I p).symm (F.fn x.val) ∈ (localChart I q).source
    change (localChart I p).symm (F.fn x.val) = _ at e
    rw [e]
    exact (localChart I q).map_target (realPoint (d.app (bodyPoint x))).property
  let G : Map W (common I p q) := ⟨F.fn,F.smooth,fun t ht => on ⟨t,ht⟩⟩
  have l : (leg I p q).comp (realizeMap G) = realizeMap F := by
    rw [leg_eq, realize_comp]
    exact realization_congr _ _ fun _ => rfl
  have k : (into I p).comp (realizeMap F) =
      (into I q).comp ((other I p q).comp (realizeMap G)) := by
    rw [← l]
    exact Morph.ext fun A x => joined ((realizeMap G).app x)
  rw [k]
  apply congrArg (into I q).comp
  apply chart_ext
  intro x
  exact into_injective q ((congrArg (fun a => a.app (bodyPoint x)) k.symm).trans (h x))

end Spacetime
end GR.Synthetic
