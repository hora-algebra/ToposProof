import GR.SyntheticManifold
import GR.PathFields

/-!
# Open inclusions and the two legs of a manifold overlap

A point of an open subobject is a tuple, with a domain condition on
reductions. Thus an inclusion preserves the tuple even at a nonreduced
stage. The substitutions used by the atlas are exactly the scalar actions
of these maps and the chart transitions.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth
open scoped ContDiff Manifold

variable {I J : Type} [Fintype I] [Fintype J] {U V : Domain I} {W : Domain J} {A : Stage}

def includeOpen (h : V.carrier ⊆ U.carrier) : Morph (openSpace V) (openSpace U) where
  app x := ⟨x.val, fun p hp => h (x.property p hp)⟩
  natural _ _ := rfl

theorem inclusion_eq (h : V.carrier ⊆ U.carrier) : realizeMap (inclusion h) = includeOpen h := by
  apply Morph.ext
  intro A x
  apply Subtype.ext
  funext i
  have e : (inclusion h).pullback (coord U i) = coord V i :=
    Smooth.ext fun t => (inclusion h).pull_apply _ t
  rw [realizeMap_apply, e]
  exact A.projections x.property i

theorem incl_inj (h : V.carrier ⊆ U.carrier) :
    Function.Injective ((includeOpen h).app (A:=A)) :=
  fun _ _ e => Subtype.ext (congrArg (fun a : Pt U A => a.val) e)

theorem realization_congr (F G : Map U W) (e : ∀ x : Point U, F.fn x.val = G.fn x.val) :
    realizeMap F = realizeMap G :=
  (faithful _ _).mpr fun x => Subtype.ext (e x)

theorem map_val (F : Map U W) (x : Pt U A) (p : A.ring →+* ℝ) (hp : p ∈ A.faces) :
    (fun i => p (((realizeMap F).app x).val i)) = F.fn (fun i => p (x.val i)) := by
  funext j
  rw [realizeMap_apply, A.reduce _ p hp, Map.pull_apply]
  rfl

namespace Spacetime
open Smooth.Manifold
variable (I) {M : Type*} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

abbrev chartSpace (p : M) := openSpace (Smooth.Manifold.patch I p)
abbrev intersection (p q : M) := openSpace (common I p q)

omit [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
theorem subset (p q : M) : (common I p q).carrier ⊆ (Smooth.Manifold.patch I p).carrier :=
  fun _ h => h.1

def leg (p q : M) : Morph (intersection I p q) (chartSpace I p) := includeOpen (subset I p q)

def secondMap (p q : M) : Map (common I p q) (Smooth.Manifold.patch I q) :=
  (inclusion (subset I q p)).comp (change I p q)

def other (p q : M) : Morph (intersection I p q) (chartSpace I q) :=
  realizeMap (secondMap I p q)

omit [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
theorem leg_eq (p q : M) : leg I p q = realizeMap (inclusion (subset I p q)) :=
  (inclusion_eq _).symm

theorem factor (p q : M) :
    other I p q = (leg I q p).comp (realizeMap (change I p q)) := by
  rw [leg_eq, realize_comp]
  rfl

omit [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
theorem leg_injective (p q : M) : Function.Injective ((leg I p q).app (A:=A)) :=
  incl_inj _

theorem exchange (p q : M) (x : Pt (common I p q) A) :
    (other I q p).app ((realizeMap (change I p q)).app x) = (leg I p q).app x := by
  have e : (other I q p).comp (realizeMap (change I p q)) = leg I p q := by
    rw [other, realize_comp, leg_eq]
    exact realization_congr _ _ fun t => (transition I p q).left_inv t.property
  exact congrArg (fun F => F.app x) e

variable [DecidableEq I]

theorem left_subst (p q : M) :
    ((atlas I M).left (p,q)).f = Synthetic.restrict (leg I p q) := by
  rw [leg_eq]
  apply RingHom.ext
  intro g
  obtain ⟨f,rfl⟩ := (smoothEquiv (Smooth.Manifold.patch I p)).surjective g
  refine Eq.trans ?_ (restrict_smooth (inclusion (subset I p q)) f).symm
  exact ((presentation I M).onPatch p).change_apply
    ((presentation I M).onOverlap (p,q)) ((classicalAtlas I M).left (p,q)) f

theorem right_subst (p q : M) :
    ((atlas I M).right (p,q)).f = Synthetic.restrict (other I p q) := by
  apply RingHom.ext
  intro g
  obtain ⟨f,rfl⟩ := (smoothEquiv (Smooth.Manifold.patch I q)).surjective g
  refine Eq.trans ?_ (restrict_smooth (secondMap I p q) f).symm
  exact (((presentation I M).onPatch q).change_apply
    ((presentation I M).onOverlap (p,q)) ((classicalAtlas I M).right (p,q)) f).trans
      (congrArg (smoothEquiv (common I p q)) ((change I p q).pull_comp (inclusion (subset I q p)) f))

end Spacetime
end GR.Synthetic
