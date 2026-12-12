import GR.Maxwell
import GR.Descent
import GR.PerfectPairing

/-!
# Maxwell stress is a global covariant tensor

Both the inverse-metric pairing of two field-strength rows and its
trace adjustment commute with arbitrary chart restrictions.
-/
namespace GR
open PerfectPairing
universe u v w x
variable {I : Type u} [Fintype I] {A B : Type*} [CommRing A] [CommRing B]

def insertField (F : I → I → A) (v : I → A) (j : I) : A := ∑ i, v i * F i j

theorem maxwellSq_pair (h F : I → I → A) (v w : I → A) :
    gram (maxwellSq h F) v w = cotangentPair h (insertField F v) (insertField F w) := by
  simp only [gram,maxwellSq,cotangentPair,insertField,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  have e (i : I) :
      (∑ a, ∑ b, ∑ j, v a * w i * (h b j * (F a b * F i j))) =
      ∑ b, ∑ j, ∑ a, h b j * (v a * F a b * (w i * F i j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem maxwellSq_map (f : A →+* B) (h F : I → I → A) (i j : I) :
    f (maxwellSq h F i j) = maxwellSq (fun a b => f (h a b)) (fun a b => f (F a b)) i j := by
  simp only [maxwellSq,cotangentPair,map_sum,map_mul]

variable [DecidableEq I] {d : I → A → A} {D : I → B → B}
  {f : A →+* B} {J K : I → I → B}

theorem maxwellSq_chart (ch : Chart d D f J K) (h F : I → I → A) :
    maxwellSq (pullInv f K h) (pull f J F) = pull f J (maxwellSq h F) := by
  let rows := fun a i => ∑ b, J b i * f (F a b)
  have first (i : I) : pull f J F i = insertField rows (fun a => J a i) := by
    funext j
    simp only [rows,insertField,pull,Finset.mul_sum,mul_assoc]
  have dot (a b : I) : maxwellSq (pullInv f K h) rows a b = f (maxwellSq h F a b) := by
    let z := fun i j => F a i * F b j
    have eq : (fun i j => rows a i * rows b j) = pull f J z := by
      funext i j
      simp only [rows,pull,z,map_mul,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    exact (congrArg (trace (pullInv f K h)) eq).trans (trace_chart ch h z)
  funext i j
  rw [maxwellSq, first,first,← maxwellSq_pair]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg (J a i * J b j * ·) (dot a b)

theorem maxwellStress_chart (ch : Chart d D f J K) (g h F : I → I → A) (half : A) :
    maxwellStress (pull f J g) (pullInv f K h) (pull f J F) (f half) =
      pull f J (maxwellStress g h F half) := by
  have e := einstein_chart ch g h (maxwellSq h F) (half * half) 0
  rw [map_mul,map_zero,← maxwellSq_chart ch] at e
  unfold einstein at e
  unfold maxwellStress
  simpa only [zero_sub] using e

variable {U : Type w} {W : Type x} {X : Atlas.{u,v,w,x} I U W}

def Atlas.Geometry.electromagnetic (m : X.Geometry) (F : X.Tensor) : X.Tensor :=
  ⟨fun q => maxwellStress (m.g.val q) (m.h q) (F.val q) (m.half q), by
    intro a
    rw [← maxwellStress_chart (X.left a).chart,← maxwellStress_chart (X.right a).chart,
      m.g.property,m.inverse_match,F.property,m.half_match]⟩

end GR
