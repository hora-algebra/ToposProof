import GR.ActionDensity

/-!
# First-jet boundary conditions

For arbitrary lifts, the inverse metric perturbation determines the
metric perturbation. Vanishing of the former and its first derivatives
at a point forces the boundary current to vanish there. Merely prescribing
the values of the metric is not the boundary condition used here.
-/
namespace GR.Variation.Lift
open TrivSqZeroExt
open scoped DualNumber
variable {A I B : Type*} [CommRing A] [Fintype I] [DecidableEq I]
  {g h K : I → I → A} {ρ : A} (l : Lift g h ρ K)

theorem lowered (m : Metric g h) (i j : I) :
    (l.G i j).snd = -(∑ a, g j a * (∑ b, g i b * K b a)) := by
  have hK (a : I) : (∑ b, h a b * (l.G i b).snd) = -(∑ b, g i b * K b a) := by
    have e := congrArg TrivSqZeroExt.snd (l.metric.inv i a)
    rw [snd_sum] at e
    change (∑ b, ((l.G i b).fst * K b a + (l.G i b).snd * h b a)) = _ at e
    rw [Finset.sum_add_distrib] at e
    have z : (∑ b, g i b * K b a) + ∑ b, h a b * (l.G i b).snd = 0 := by
      simp only [l.base] at e
      have u : (∑ b, h a b * (l.G i b).snd) = ∑ b, (l.G i b).snd * h b a := by
        exact Finset.sum_congr rfl fun b _ => by rw [m.invSymm a b,mul_comm]
      rw [u,e]
      split <;> rfl
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans z)
  have e := lower_raise m (fun b => (l.G i b).snd) j
  simp only [hK, mul_neg,Finset.sum_neg_distrib] at e
  exact e.symm

omit [Fintype I] [DecidableEq I] in
private theorem product_snd (a b : A[ε]) : (a*b).snd = a.fst * b.snd + a.snd * b.fst := rfl

omit [Fintype I] [DecidableEq I] [CommRing A] in
private theorem raised_snd (i j : I) : (raised h K i j).snd = K i j := rfl

omit [Fintype I] [DecidableEq I] [CommRing A] in
private theorem prolong_snd (d : I → A → A) (i : I) (a : A[ε]) :
    (prolong d i a).snd = d i a.snd := rfl

variable [CommRing B] {d : I → A → A} (m : Metric g h) (hd : Partial d)
  (p : A →+* B) (zero : ∀ i j, p (K i j) = 0) (jet : ∀ k i j, p (d k (K i j)) = 0)
include m hd zero jet

theorem lowered_derivative (k i j : I) : p (d k (l.G i j).snd) = 0 := by
  rw [l.lowered m]
  simp only [hd.neg,hd.sum,hd.mul,map_neg,map_sum,map_add,map_mul,
    zero,jet,mul_zero,Finset.sum_const_zero,add_zero,neg_zero]

theorem connection_zero (half : A) (a i j : I) :
    p (l.connection d half a i j).snd = 0 := by
  have e := l.lowered_derivative m hd p zero jet
  rw [connection,christoffel,snd_sum]
  simp only [product_snd,snd_sub,snd_add,prolong_snd,raised_snd,snd_inl,
    map_sum,map_add,map_mul,map_sub,e,zero,zero_mul,mul_zero,
    add_zero,sub_zero,Finset.sum_const_zero]

theorem current_zero (half : A) (a : I) : p (l.current d half a) = 0 := by
  have e := l.connection_zero m hd p zero jet half
  simp only [current,trace,adjust,contraction,map_mul,map_sum,map_sub,apply_ite p,
    e,map_zero,Finset.sum_const_zero,ite_self,sub_zero,mul_zero]

end GR.Variation.Lift
