import GR.Microlinear

/-!
# A fan of first-order directions

The algebra of K infinitesimal axes meeting at their origins is the fibre
product of copies of A[ε] over A. All products of two pure infinitesimals
vanish here. This is different from the double dual used for holonomy.
A weighted diagonal substitutes cₖ ε for the k-th axis parameter.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth TrivSqZeroExt
open scoped DualNumber Classical

namespace Fan

abbrev diagram (A : Stage) (K : Type) : Diagram (Option K) K where
  obj
    | none => A
    | some _ => A.tangent
  src k := some k
  dst _ := none
  hom _ := reduceBase A

abbrev stage (A : Stage) (K : Type) := (diagram A K).limit

variable {A : Stage} {K I : Type}

abbrev base (A : Stage) (K : Type) : Arrow (stage A K) A := (diagram A K).leg none
abbrev ray (A : Stage) (k : K) : Arrow (stage A K) A.tangent := (diagram A K).leg (some k)

theorem reduces (A : Stage) (k : K) : (reduceBase A).comp (ray A k) = base A K :=
  (diagram A K).comm k

theorem origin (z : (stage A K).ring) (k : K) :
    ((ray A k).hom z).fst = (base A K).hom z := z.property k

theorem mixed_zero (x y : (stage A K).ring)
    (hx : (base A K).hom x = 0) (hy : (base A K).hom y = 0) : x*y = 0 := by
  apply (diagram A K).joint
  rintro (_ | k)
  · change (base A K).hom (x*y) = (base A K).hom 0
    rw [map_mul, hx, zero_mul, map_zero]
  · change (ray A k).hom (x*y) = (ray A k).hom 0
    rw [map_mul, map_zero]
    apply TrivSqZeroExt.ext
    · rw [fst_mul, origin, hx, zero_mul, fst_zero]
    · rw [DualNumber.snd_mul, origin, origin, hx, hy, zero_mul, mul_zero, add_zero, snd_zero]

variable [Fintype K] (c : K → A.ring)

def diagonalRing : (stage A K).ring →+* A.ring[ε] where
  toFun z := ((base A K).hom z, ∑ k, c k * ((ray A k).hom z).snd)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (by
    change (∑ k, c k * ((ray A k).hom (x+y)).snd) =
      (∑ k, c k * ((ray A k).hom x).snd) + ∑ k, c k * ((ray A k).hom y).snd
    simp only [map_add, snd_add, mul_add, Finset.sum_add_distrib])
  map_mul' x y := TrivSqZeroExt.ext (map_mul _ _ _) (by
    change (∑ k, c k * ((ray A k).hom (x*y)).snd) =
      (base A K).hom x * (∑ k, c k * ((ray A k).hom y).snd) +
      (∑ k, c k * ((ray A k).hom x).snd) * (base A K).hom y
    simp only [map_mul, DualNumber.snd_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [origin x k, origin y k]; ring)

theorem diagonal_faces : (stage A K).Reduction A.tangent.toBase (diagonalRing c) := by
  rintro _ ⟨p,hp,rfl⟩
  exact (base A K).faces p hp

omit [Fintype K] in
theorem ray_slope [Fintype I] {U : Domain I} {x : I → (stage A K).ring}
    (hx : (stage A K).In U x) (f : Fn U) (k : K) :
    ((ray A k).hom ((stage A K).act hx f)).snd =
      ∑ i, ((ray A k).hom (x i)).snd * A.act (hx.map (base A K).faces) (d i f) := by
  classical
  rw [Arrow.natural]
  change Stage.velocity (hx.map (ray A k).faces) f = _
  unfold Stage.velocity
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 3
  funext j
  exact origin _ _

def diagonal : Arrow (stage A K) A.tangent where
  hom := diagonalRing c
  real r := by
    apply TrivSqZeroExt.ext
    · exact (base A K).real r
    · change (∑ k, c k * ((ray A k).hom ((stage A K).scalar r)).snd) = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [(ray A k).real]
      exact mul_zero (c k)
  faces := diagonal_faces c
  natural {I} _ {U} {x} hx f := by
    apply TrivSqZeroExt.ext
    · exact (base A K).natural hx f
    · change (∑ k, c k * ((ray A k).hom ((stage A K).act hx f)).snd) =
        Stage.velocity (hx.map (diagonal_faces c)) f
      simp only [ray_slope hx f, Stage.velocity, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ k, c k * (((ray A k).hom (x i)).snd *
        A.act (hx.map (base A K).faces) (d i f))) =
        (∑ k, c k * ((ray A k).hom (x i)).snd) *
        A.act (hx.map (base A K).faces) (d i f)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end Fan
end GR.Synthetic
