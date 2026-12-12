import GR.ThickeningMap

/-!
# Taylor expansion in several mutually annihilating directions

Iterate the one-parameter Taylor law, keeping every first derivative.
Products of distinct directions vanish in this lemma. It cannot be used
to discard the mixed term between successive blocks.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
variable {I K R : Type} [Fintype I] [CommRing R] {A : Stage}
  {U : Domain I}

def JointZero (t : K → R) : Prop := ∀ i j, t i * t j = 0

namespace JointZero
variable {t : K → R} (h : JointZero t)

include h in
theorem left_sum (a : K → R) (i : K) (s : Finset K) :
    t i * (∑ j ∈ s, t j * a j) = 0 := by
  simp only [Finset.mul_sum,← mul_assoc,h _ _,zero_mul,Finset.sum_const_zero]

include h in
theorem products (a b : K → R) (s : Finset K) :
    (∑ i ∈ s, t i * a i) * (∑ j ∈ s, t j * b j) = 0 := by
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_right_comm,h.left_sum,zero_mul]

include h in
theorem reduced (p : R →+* ℝ) (i : K) : p (t i) = 0 :=
  mul_self_eq_zero.mp (by rw [← map_mul,h i i,map_zero])

variable {x : I → A.ring} {t : K → A.ring} (j : JointZero t) (hx : A.In U x)
  (v : K → I → A.ring) (s : Finset K)

include j hx in
theorem admissible :
    A.In U (fun l => x l + ∑ i ∈ s, t i * v i l) := by
  intro p hp
  simpa only [map_add,map_sum,map_mul,j.reduced p,zero_mul,Finset.sum_const_zero,add_zero]
    using hx p hp

include j hx in
theorem taylor [DecidableEq I] (f : Fn U) :
    A.act (j.admissible hx v s) f =
    A.act hx f + ∑ i ∈ s, t i * ∑ l, v i l * A.act hx (d l f) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp only [Finset.sum_empty,add_zero]
  | @insert i s hi ih =>
    have step : A.act (j.admissible hx v (insert i s)) f =
        A.act ((j.admissible hx v s).move (j i i) (v i)) f := by
      congr 2
      funext l
      rw [Finset.sum_insert hi]
      ring
    have terms (l : I) :
        t i * (v i l * A.act (j.admissible hx v s) (d l f)) =
        t i * (v i l * A.act hx (d l f)) := by
      rw [ih, mul_left_comm, mul_add, j.left_sum, add_zero,mul_left_comm]
    rw [step, A.taylor (j.admissible hx v s) (t i) (j i i) (v i) f, ih, Finset.sum_insert hi, Finset.mul_sum, Finset.mul_sum (s:=Finset.univ)
      (a:=t i)]
    simp only [terms]
    ring

end JointZero
end GR.Synthetic.Formal
