import GR.Amplitude
import Mathlib.Tactic.LinearCombination

/-!
# Two transverse eigenlines in the constant-amplitude family

Keep the four entries of one evaluated Jacobian that control the change
in amplitude. The cancellations below take place on the amplitude ideal.
-/

namespace GR.Wave
open SDG

variable {S : Type} [CommRing S]

theorem transverse_row (c s : S) (hc : c + c = 1)
    (a : Fin 4) (ha : a = 2 ∨ a = 3) (b i j : Fin 4) :
    familyR c s a b i j =
      (if b = 0 then
        (if i = a then (if j = 0 then const _ (if a = 2 then -s else s) else 0) else 0) -
        (if j = a then (if i = 0 then const _ (if a = 2 then -s else s) else 0) else 0)
       else 0) := by
  have D := partial_deriv (S:=S) (I:=Fin 4)
  have v : deriv 1 (family s) = 0 := by
    simp [family, profile, D.mul, D.sub, deriv_const, deriv_coord]
  let z := const (Fin 4) (if a = 2 then -s else s)
  have h : const (Fin 4) c + const (Fin 4) c = 1 := by rw [← map_add, hc, map_one]
  have ga (p q : Fin 4) :
      gamma deriv (family s) (const _ c) a p q =
        if p = 0 ∧ q = 0 then z * coord S a else 0 := by
    rcases ha with rfl | rfl
    · simp [gamma, z, family, profile, D.mul, D.sub, deriv_const, deriv_coord]
      split
      case isFalse => rfl
      linear_combination -(const (Fin 4) s * coord S 2) * h
    · simp [gamma, z, family, profile, D.mul, D.sub, deriv_const, deriv_coord]
      split
      case isFalse => rfl
      linear_combination (const (Fin 4) s * coord S 3) * h
  have gg (p q k : Fin 4) :
      gamma deriv (family s) (const _ c) a p k *
        gamma deriv (family s) (const _ c) k q b = 0 := by
    rw [ga]
    split
    · next hp => rw [hp.2, u_up, mul_zero]
    · exact zero_mul _
  rw [familyR, connection _ _ _ D v, curvature]
  simp only [gg, sub_self, Finset.sum_const_zero, add_zero]
  rw [ga, ga, apply_ite (deriv i), apply_ite (deriv j)]
  have dz (r : Fin 4) : deriv r (z * coord S a) = if r = a then z else 0 := by
    simp [D.mul, z, deriv_const, deriv_coord, mul_ite]
  rw [dz, dz, D.zero, D.zero]
  by_cases hb : b = 0
  · simp only [hb, and_true, ↓reduceIte]
    unfold z
    split_ifs <;> rfl
  · simp [hb]

theorem tidal_column (c t : S) (hc : c+c=1) (l : Fin 4) :
    familyR c t l 0 2 0 = if l = 2 then -const _ t else 0 := by
  have D := partial_deriv (S:=S) (I:=Fin 4)
  have v : deriv 1 (family t) = 0 := by
    simp [family, profile, D.mul, D.sub, deriv_const, deriv_coord]
  fin_cases l
  · rw [familyR, connection _ _ _ D v]
    simp [curvature, u_up, D.zero]
  · rw [familyR, connection _ _ _ D v]
    simp [curvature, gamma, Fin.sum_univ_four, family, profile, D.mul, D.sub,
      D.add, deriv_const, deriv_coord, D.zero]
  · exact (family_vacuum c t hc 0).2.2.2
  · simp [transverse_row c t hc 3 (.inr rfl)]

end GR.Wave
