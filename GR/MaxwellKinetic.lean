import GR.Maxwell
import GR.DualDensity

/-!
# The electromagnetic kinetic term over the dual numbers

Hold the field strength fixed and vary the inverse metric. Its two
occurrences in the contraction of the field strength give identical
contributions by antisymmetry.
-/
namespace GR.Variation
open TrivSqZeroExt
open scoped DualNumber
variable {A I : Type*} [CommRing A] [Fintype I]

def kinetic (h F : I → I → A) : A := trace h (maxwellSq h F)

def constantField (F : I → I → A) (i j : I) : A[ε] := inl (F i j)

theorem exchange (h K F : I → I → A) (alt : ∀ i j, F i j = -F j i) :
    trace h (maxwellSq K F) = trace K (maxwellSq h F) := by
  simp only [trace,maxwellSq,cotangentPair,Finset.mul_sum]
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [alt i a,alt j b]
  ring

theorem kinetic_base (h K F : I → I → A) :
    (kinetic (raised h K) (constantField F)).fst = kinetic h F := by
  have f (x : I → A[ε]) : (∑ i, x i).fst = ∑ i, (x i).fst := fst_sum _ _
  have r (i j : I) : (raised h K i j).fst = h i j := rfl
  simp only [kinetic,trace,maxwellSq,cotangentPair,f,constantField,fst_mul,r,fst_inl]

theorem kinetic_inverse (h K F : I → I → A) (alt : ∀ i j, F i j = -F j i) :
    (kinetic (raised h K) (constantField F)).snd =
      trace K (maxwellSq h F) + trace K (maxwellSq h F) := by
  have f (x : I → A[ε]) : (∑ i, x i).fst = ∑ i, (x i).fst := fst_sum _ _
  have s (x : I → A[ε]) : (∑ i, x i).snd = ∑ i, (x i).snd := snd_sum _ _
  have r (i j : I) : (raised h K i j).fst = h i j := rfl
  have t (i j : I) : (raised h K i j).snd = K i j := rfl
  conv => rhs; lhs; rw [← exchange h K F alt]
  simp only [kinetic,trace,maxwellSq,cotangentPair,f,s,constantField,fst_mul,
    DualNumber.snd_mul,r,t,fst_inl,snd_inl,zero_mul,mul_zero,add_zero,zero_add,
    Finset.sum_add_distrib]

end GR.Variation
