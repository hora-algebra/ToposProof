import GR.TidalLines
import GR.Point
import GR.Moduli

/-! Pointwise transport on the ideal of the amplitude. -/

namespace GR.Wave
open SDG

variable {S : Type} [CommRing S]

/-- Four equations at a single point. Here l, w, x, y are the entries
Jᵘᵤ, Jᵘₓ, Jˣₓ, Jʸₓ respectively, with the last subscript denoting a column. -/
structure LineData (s t l w x y : S) : Prop where
  null : w * s = 0
  norm : (x^2 + y^2) * s = s
  plus : x * (t - l^2 * s) = 0
  minus : y * (t + l^2 * s) = 0

/-- A two-sided equivalence gives reverse divisibility. -/
theorem reverse_dvd (c s t : S) (hc : c+c=1)
    (G H : Fin 4 → Obs S (Fin 4))
    (hg : ∀ i, substMap G (H i) = coord S i)
    (hh : ∀ i, substMap H (G i) = coord S i)
    (iso : pull (substMap G) (jacobian G) (g (family s)) = g (family t)) : t ∣ s :=
  Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp
    (amplitude_ideal c s t hc G H hg hh iso).le)

variable {f : Obs S (Fin 4) →+* Obs S (Fin 4)}
variable {J K : Fin 4 → Fin 4 → Obs S (Fin 4)}

private theorem zero_output (c s : S) (b i j : Fin 4) : familyR c s 0 b i j = 0 := by
  have D := partial_deriv (S:=S) (I:=Fin 4)
  have v : deriv 1 (family s) = 0 := by
    simp [family, profile, D.mul, D.sub, deriv_const, deriv_coord]
  rw [familyR, connection _ _ _ D v]
  simp [curvature, u_up, D.zero]

private theorem row_equation (c s t : S) (hc : c+c=1)
    (ch : Chart deriv deriv f J K)
    (fix : ∀ u : S, f (const (Fin 4) u) = const (Fin 4) u)
    (iso : pull f J (g (family s)) = g (family t))
    (a : Fin 4) (ha : a = 2 ∨ a = 3) :
    J a 2 * -const _ t =
      J 0 0 * J a 2 * J 0 0 * const _ (if a = 2 then -s else s) -
      J 0 0 * J 0 2 * J a 0 * const _ (if a = 2 then -s else s) := by
  have takeOut (P : Prop) [Decidable P] (u : Fin 4 → Obs S (Fin 4)) :
      (∑ i, if P then u i else 0) = if P then (∑ i, u i) else 0 := by
    by_cases h : P <;> simp [h]
  have e := wave_transform c s t hc ch fix iso a 0 2 0
  simp only [tidal_column c t hc, transverse_row c s hc a ha, apply_ite f, map_zero,
    map_sub, fix, mul_ite, mul_zero, mul_sub, takeOut, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  exact e

theorem line_data (p : Fin 4 → S) (c s t : S) (hc : c+c=1) (back : t ∣ s)
    (ch : Chart deriv deriv f J K)
    (fix : ∀ u : S, f (const (Fin 4) u) = const (Fin 4) u)
    (iso : pull f J (g (family s)) = g (family t)) :
    LineData s t (evalAt p (J 0 0)) (evalAt p (J 0 2))
      (evalAt p (J 2 2)) (evalAt p (J 3 2)) := by
  have e := wave_transform c s t hc ch fix iso 0 0 2 0
  simp [tidal_column c t hc, zero_output, mul_ite] at e
  have wt := congrArg (evalAt p) e
  simp only [map_mul, evalAt_const, map_zero] at wt
  have ws : evalAt p (J 0 2) * s = 0 := by
    obtain ⟨q, hq⟩ := back
    rw [hq, ← mul_assoc, wt, zero_mul]
  refine ⟨ws, ?_, ?_, ?_⟩
  · have m := congrArg (evalAt p) (congrFun (congrFun iso 2) 2)
    simp [pull, Fin.sum_univ_four, g] at m
    linear_combination s * m - (evalAt p (J 0 2) * evalAt p (f (family s)) +
      2 * evalAt p (J 1 2)) * ws
  · have ex := congrArg (evalAt p) (row_equation c s t hc ch fix iso 2 (.inl rfl))
    simp only [map_mul, map_neg, map_sub, evalAt_const, ↓reduceIte] at ex
    linear_combination -ex - (evalAt p (J 0 0) * evalAt p (J 2 0)) * ws
  · have ey := congrArg (evalAt p) (row_equation c s t hc ch fix iso 3 (.inr rfl))
    simp [evalAt_const] at ey
    linear_combination -ey + (evalAt p (J 0 0) * evalAt p (J 3 0)) * ws

end GR.Wave
