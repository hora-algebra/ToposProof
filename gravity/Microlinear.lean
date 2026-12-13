import gravity.Rays
import GR.GluedLimits

/-! Sheafification of any space preserving fans has internal microlinearity
for finite fans. The comparison sends a filler to its actual restrictions. -/
namespace ToposProof.Gravity.Disk
open GR.Synthetic GR.Synthetic.Formal
open scoped ContDiff _root_.Manifold
noncomputable section
universe u
variable {A : Stage} {X : Space.{u}} (K : Type) [Fintype K]

def rays (X : Space.{u}) : Morph (jet (axes K) X) (tuples X K) where
  app {A} x := {
    atPoint := X.map (Fan.base A K) x
    paths i := X.map (Fan.ray A i) x
    based i := by erw [← X.composition, Fan.reduces] }
  natural {A B} φ x := by
    apply PathTuple.ext
    · change X.map φ (X.map (Fan.base A K) x) =
        X.map (Fan.base B K) (X.map ((axes K).map φ) x)
      erw [← X.composition, ← X.composition]
      exact congrArg (fun f => X.map f x) (Arrow.ext fun u => ((axes K).base_map φ u).symm)
    · intro i
      change X.map φ.tangent (X.map (Fan.ray A i) x) =
        X.map (Fan.ray B i) (X.map ((axes K).map φ) x)
      erw [← X.composition, ← X.composition]
      exact congrArg (fun f => X.map f x) (ray_map (axes K) φ i).symm

variable (h : Fans X)
include h in
theorem rays_bijective (A : Stage) : Function.Bijective ((rays K X).app (A := A)) := by
  have lift (p : PathTuple X K A) : ∃! z, (rays K X).app z = p := by
    let c : (i : Option K) → X.obj ((Fan.diagram A K).obj i)
      | none => p.atPoint
      | some i => p.paths i
    obtain ⟨z,hz,u⟩ := h A K c p.based
    refine ⟨z,PathTuple.ext (hz none) (fun i => hz (some i)),fun y hy => u y ?_⟩
    rintro (_ | i)
    · exact congrArg PathTuple.atPoint hy
    · exact congrArg (fun t => t.paths i) hy
  exact ⟨fun _ y e => (lift ((rays K X).app y)).unique e rfl, fun p => (lift p).exists⟩

include h in
theorem rays_local : LocalIso (rays K X) where
  onto {_} y U φ := local_of_mem ((rays_bijective K h U.alg).surjective ((tuples X K).map φ y))
  reflect {A} {_ _} e := EqualLocally.of_eq ((rays_bijective K h A).injective e)

def split : Iso (members (axes K) (complete X)) (based (complete X) K) :=
  comparison (inject_local _ X) ((tuple_local X K).comp (rays_local K h))
    (IsSheaf.exp (complete_sheaf X) _) (based_sheaf (complete_sheaf X) _)

theorem split_leg (i : K) :
    (Fibre.legMap (atZero (complete X)) i).comp (split K h).hom =
      restrict (axes K) i (complete X) := by
  apply (inject_local (axes K) X).ext (IsSheaf.exp (complete_sheaf X) Delta)
  apply Morph.ext
  intro A x
  change ((split K h).component A ((inject (axes K) X).app x)).leg i =
    (restrict (axes K) i (complete X)).app ((inject (axes K) X).app x)
  unfold split
  erw [comparison_apply (inject_local _ X) ((tuple_local X K).comp (rays_local K h))
    (IsSheaf.exp (complete_sheaf X) _) (based_sheaf (complete_sheaf X) _) x,restrict_inject]
  rfl

theorem legs (i : K) (z : (members (axes K) (complete X)).obj A) :
    ((split K h).hom.app z).leg i = (restrict (axes K) i (complete X)).app z :=
  congrArg (fun f => f.app z) (split_leg K h i)

include h in
theorem filler [Nonempty K] (v : (based (complete X) K).obj A) :
    ∃! z : (members (axes K) (complete X)).obj A,
      ∀ i : K, (restrict (axes K) i (complete X)).app z = v.leg i := by
  let e := (split K h).component A
  refine ⟨e.symm v,fun i => (legs K h i _).symm.trans ?_,fun z hz => e.injective ?_⟩
  · exact congrArg (fun t => t.leg i) (e.apply_symm_apply v)
  · rw [e.apply_symm_apply]
    have eq (i : K) : (e z).leg i = v.leg i := (legs K h i z).trans (hz i)
    obtain ⟨i⟩ := ‹Nonempty K›
    exact Fibre.ext (((e z).origin i).symm.trans
      ((congrArg (atZero _).app (eq i)).trans (v.origin i))) eq

def manifold (I : Type) [Fintype I] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :
    Iso (members (axes K) (complete (Spacetime.glued I M)))
        (based (complete (Spacetime.glued I M)) K) :=
  split K (Spacetime.glued_fan I M)

#print axioms manifold
#print axioms filler
end
end ToposProof.Gravity.Disk
