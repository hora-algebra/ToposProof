import GR.FluidEuler
import GR.AtlasConnection

/-!
# Descent of the perfect fluid stress

The vector field, energy density and pressure determine a matching
covariant tensor. Its value at any pair of test vectors is characterized
solely by metric pairings and scalar operations.
-/
namespace GR
open PerfectPairing
universe u v w x y
variable {I : Type u} [Fintype I]

namespace Flow
variable {A B : Type*} [CommRing A] [CommRing B]

theorem stress_map (f : A →+* B) (g : I → I → A) (u : I → A) (e p : A) (i j : I) :
    f (stress g u e p i j) =
      stress (fun a b => f (g a b)) (fun a => f (u a)) (f e) (f p) i j := by
  simp only [stress,lower,map_add,map_mul,map_sum]

theorem stress_pair (g : I → I → A) (u : I → A) (e p : A) (v w : I → A) :
    gram (stress g u e p) v w = (e+p) * gram g v u * gram g w u + p * gram g v w := by
  rw [contraction g v u, contraction g w u]
  simp only [gram,form,stress,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ·
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Flow

variable [DecidableEq I] {L : Patch.{u,v} I} {N : Patch.{u,y} I}

theorem Restriction.lower (r : Restriction L N) (g : I → I → L.ring) (u : I → L.ring) (i : I) :
    PerfectPairing.lower (pull r.f r.J g) (r.vec u) i =
      ∑ a, r.J a i * r.f (PerfectPairing.lower g u a) := by
  simp only [PerfectPairing.lower,pull,Finset.sum_mul,map_sum,map_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← r.vec_push u b,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Restriction.stress (r : Restriction L N) (g : I → I → L.ring)
    (u : I → L.ring) (e p : L.ring) :
    pull r.f r.J (Flow.stress g u e p) =
      Flow.stress (pull r.f r.J g) (r.vec u) (r.f e) (r.f p) := by
  funext i j
  rw [Flow.stress,r.lower,r.lower]
  simp only [pull,Flow.stress,map_add,map_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,
    Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ·
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {U : Type w} {W : Type x} {X : Atlas.{u,v,w,x} I U W}

def Atlas.fluid (g : X.Tensor) (u : X.Vector) (e p : X.Scalar) : X.Tensor :=
  ⟨fun z => Flow.stress (g.val z) (u.val z) (e.val z) (p.val z), by
    intro a
    rw [Restriction.stress,Restriction.stress,g.property,u.property,e.property,p.property]⟩

end GR
