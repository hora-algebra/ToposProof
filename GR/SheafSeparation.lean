import GR.SheafBalance

/-!
# Faithfulness of chart representatives at each formal test

Two generalized chart representatives that agree after passage to
the associated sheaf already agree on their common formal domain.
The overlap condition uses reductions, while the equality of the
coordinates uses all coefficients.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {I : Type} [Fintype I]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def Separated (X : Space.{u}) :=
  ∀ W : Test, Function.Injective ((unitMap X).app (A:=W.alg))

theorem Gluing.sep (h : Gluing X) : Separated X := by
  intro W x y e
  exact h.local_eq W ((unit_local X).reflect e W (Arrow.id _))

theorem chart_separated {p q : M} (W : Test) (x : Here I p W.alg) (y : Here I q W.alg)
    (e : (unitMap (glued I M)).app ((into I p).app x) =
      (unitMap (glued I M)).app ((into I q).app y)) :
    (into I p).app x = (into I q).app y := by
  have l := (unit_local (glued I M)).reflect e W (Arrow.id _)
  have h : W.alg.In (Smooth.Manifold.common I p q) x.val := by
    intro a ha
    obtain ⟨t,rfl⟩ := faces W.shape W.dom a ha
    obtain ⟨V,i,m,u⟩ := l t
    let ρ := W.res i
    let z : Point V := ⟨t.val,m⟩
    have s := (same_iff ((chartSpace I p).map ρ x) ((chartSpace I q).map ρ y)).mp u
    obtain ⟨r,hr,_⟩ := s
    have k := r.property (value W.shape z) (value_face _ _)
    have c : r.val = fun j => ρ.hom (x.val j) := congrArg Subtype.val hr
    rw [c] at k
    have eq : (fun j => value W.shape z (ρ.hom (x.val j))) =
        (fun j => value W.shape t (x.val j)) := funext fun j => cut_value W.shape i z _
    rw [eq] at k
    exact k
  let r : Pt (Smooth.Manifold.common I p q) W.alg := ⟨x.val,h⟩
  refine (same_iff _ _).mpr ⟨r,rfl,?_⟩
  apply (gluing_open _).local_eq W
  intro t
  obtain ⟨V,i,m,u⟩ := l t
  refine ⟨V,i,m,?_⟩
  apply into_injective q
  exact ((into I q).natural _ _).symm.trans
    ((congrArg ((glued I M).map (W.res i)) (joined r).symm).trans (Eq.trans u
      ((into I q).natural _ _)))

theorem separated (I : Type) [Fintype I] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] : Separated (glued I M) := by
  intro W x y e
  obtain ⟨p,x,rfl⟩ := representatives x
  obtain ⟨q,y,rfl⟩ := representatives y
  exact chart_separated W x y e

end GR.Synthetic.Formal
