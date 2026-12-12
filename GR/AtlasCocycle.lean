import GR.OverlapMaps

/-!
# The equivalence relation on generalized chart points

A change of charts at a nonreduced stage is determined by smooth
substitution on the actual overlap. Transitivity is proved on the open
triple intersection before evaluation in the test algebra. Equality of
real reductions alone would lose the infinitesimal information.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth GR.Smooth.Manifold
open scoped ContDiff _root_.Manifold

variable {I : Type} [Fintype I] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {A B : Stage}
  {p q r : M}

abbrev Here (I : Type) [Fintype I] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] (p : M) (A : Stage) := Pt (Smooth.Manifold.patch I p) A

def Same (x : Here I p A) (y : Here I q A) : Prop :=
  ∃ z : Pt (common I p q) A, (leg I p q).app z = x ∧ (other I p q).app z = y

namespace Same

theorem refl (x : Here I p A) : Same x x := by
  have h : A.In (common I p p) x.val := fun a ha =>
    ⟨x.property a ha, (localChart I p).map_target (x.property a ha)⟩
  have e : other I p p = leg I p p := by
    rw [other, leg_eq]
    exact realization_congr _ _ fun t => (localChart I p).right_inv t.property.1
  exact ⟨⟨x.val,h⟩,rfl,by rw [e]; rfl⟩

theorem eq {x y : Here I p A} (h : Same x y) : x = y := by
  obtain ⟨z,rfl,rfl⟩ := h
  have e : other I p p = leg I p p := by
    rw [other, leg_eq]
    exact realization_congr _ _ fun t => (localChart I p).right_inv t.property.1
  rw [e]

theorem symm {x : Here I p A} {y : Here I q A} (h : Same x y) : Same y x := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨(realizeMap (change I p q)).app z, by rw [factor]; rfl, exchange I p q z⟩

theorem map {x : Here I p A} {y : Here I q A} (h : Same x y) (φ : Arrow A B) :
    Same ((chartSpace I p).map φ x) ((chartSpace I q).map φ y) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨(intersection I p q).map φ z, ((leg I p q).natural _ _).symm,
    ((other I p q).natural _ _).symm⟩

theorem reduced {x : Here I p A} {y : Here I q A} (h : Same x y)
    (a : A.ring →+* ℝ) (ha : a ∈ A.faces) :
    (localChart I p).symm (fun i => a (x.val i)) =
    (localChart I q).symm (fun i => a (y.val i)) := by
  obtain ⟨z,rfl,rfl⟩ := h
  rw [other, map_val _ _ a ha]
  exact ((localChart I q).left_inv (z.property a ha).2).symm

variable (I p q r)

private abbrev triple := meet (common I p q) (common I p r)

omit [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
private theorem first : (triple I p q r).carrier ⊆ (common I p q).carrier := fun _ h => h.1

omit [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
private theorem last : (triple I p q r).carrier ⊆ (common I p r).carrier := fun _ h => h.2

private def middle : Map (triple I p q r) (common I q r) where
  fn := transition I p q
  smooth := (change I p q).smooth.mono (first I p q r)
  into := by
    intro t ht
    refine ⟨(localChart I q).map_source ht.1.2, ?_⟩
    change (localChart I q).symm (localChart I q ((localChart I p).symm t)) ∈ (localChart I r).source
    erw [(localChart I q).left_inv ht.1.2]
    exact ht.2.2

private theorem triangle₁ :
    (leg I q r).comp (realizeMap (middle I p q r)) =
      (other I p q).comp (includeOpen (first I p q r)) := by
  rw [leg_eq, ← inclusion_eq, other, realize_comp, realize_comp]
  exact realization_congr _ _ fun _ => rfl

private theorem triangle₂ :
    (other I q r).comp (realizeMap (middle I p q r)) =
      (other I p r).comp (includeOpen (last I p q r)) := by
  rw [← inclusion_eq, other, other, realize_comp, realize_comp]
  exact realization_congr _ _ fun t =>
    congrArg (localChart I r) ((localChart I q).left_inv t.property.1.2)

variable {I p q r}

theorem trans {x : Here I p A} {y : Here I q A} {z : Here I r A}
    (h : Same x y) (k : Same y z) : Same x z := by
  have hx : A.In (common I p r) x.val := by
    intro a ha
    refine ⟨x.property a ha, ?_⟩
    change (localChart I p).symm (fun i => a (x.val i)) ∈ (localChart I r).source
    rw [h.reduced a ha, k.reduced a ha]
    exact (localChart I r).map_target (z.property a ha)
  obtain ⟨t,rfl,rfl⟩ := h
  obtain ⟨s,e,rfl⟩ := k
  let b : Pt (triple I p q r) A := ⟨t.val, fun a ha => ⟨t.property a ha,hx a ha⟩⟩
  have hh : s = (realizeMap (middle I p q r)).app b := by
    apply leg_injective I q r
    rw [e]
    exact congrArg (fun F => F.app b) (triangle₁ I p q r).symm
  refine ⟨(includeOpen (last I p q r)).app b,rfl,?_⟩
  rw [hh]
  exact congrArg (fun F => F.app b) (triangle₂ I p q r).symm

end Same
end GR.Synthetic.Spacetime
