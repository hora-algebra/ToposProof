import GR.Amplitude

/-!
# Rigidity at a single point

The frame condition only concerns the evaluation of the Jacobian at one
point, and only certain rows and columns of that matrix are used.
-/
namespace GR.Wave
open SDG TrivSqZeroExt
open scoped DualNumber

variable {S T : Type} [CommRing S] [CommRing T]
variable {f : Obs S (Fin 4) →+* Obs S (Fin 4)}
variable {J K : Fin 4 → Fin 4 → Obs S (Fin 4)}

/-- An S-valued point of the affine chart. -/
def evalAt (x : Fin 4 → S) : Obs S (Fin 4) →+* S := ev ⟨S, RingHom.id S⟩ x

theorem evalAt_const (x : Fin 4 → S) (s : S) :
    evalAt x (const (Fin 4) s) = s := rfl

private theorem evalAt_act (x : Fin 4 → S) (s : S) (a b : Fin 4)
    {u y : Obs S (Fin 4)} (act : evalAt x u * s = (if a = b then 1 else 0) * s)
    (dv : const (Fin 4) s ∣ y) :
    evalAt x u * evalAt x y = if a = b then evalAt x y else 0 := by
  obtain ⟨z, rfl⟩ := dv
  rw [map_mul, evalAt_const, ← mul_assoc, act]
  split <;> simp

/-- Only the transverse output row on the target and the two incoming
columns on the source enter the tidal component. -/
theorem point_amplitude (x : Fin 4 → S) (c s t : S) (hc : c + c = 1)
    (ch : Chart deriv deriv f J K)
    (fix : ∀ u : S, f (const (Fin 4) u) = const (Fin 4) u)
    (iso : pull f J (g (family s)) = g (family t))
    (row : ∀ l, evalAt x (J 2 l) * t = (if 2 = l then 1 else 0) * t)
    (col : ∀ b i, i = 0 ∨ i = 2 → evalAt x (J b i) * s = (if b = i then 1 else 0) * s) :
    s = t := by
  have left (l : Fin 4) :
      evalAt x (J 2 l) * evalAt x (familyR c t l 0 2 0) =
      if 2 = l then evalAt x (familyR c t l 0 2 0) else 0 :=
    evalAt_act x t 2 l (row l) (curvature_dvd c t _ _ _ _)
  have right (b r e : Fin 4) :
      evalAt x (J b 0) * evalAt x (J r 2) * evalAt x (J e 0) *
        evalAt x (f (familyR c s 2 b r e)) =
      if e = 0 then (if r = 2 then (if b = 0 then evalAt x (f (familyR c s 2 b r e))
        else 0) else 0) else 0 := by
    have dvd : const (Fin 4) s ∣ f (familyR c s 2 b r e) := by
      obtain ⟨y, hy⟩ := curvature_dvd c s 2 b r e
      exact ⟨f y, by rw [hy, map_mul, fix]⟩
    have step (a i : Fin 4) (hi : i = 0 ∨ i = 2) :=
      evalAt_act x s a i (col a i hi) dvd
    rw [mul_assoc, mul_assoc, step e 0 (.inl rfl)]
    split
    · rw [step r 2 (.inr rfl)]
      split
      · rw [step b 0 (.inl rfl)]
      · simp
    · simp
  have eq := congrArg (evalAt x) (wave_transform c s t hc ch fix iso 2 0 2 0)
  simp only [map_sum, map_mul, left, right, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at eq
  rw [(family_vacuum c t hc 0).2.2.2, (family_vacuum c s hc 0).2.2.2,
    map_neg, map_neg, fix, map_neg, evalAt_const, evalAt_const] at eq
  exact neg_injective eq.symm

/-- One S-point with identity Jacobian after reduction suffices.
The chart need not preserve the point. -/
theorem square_zero_at_point (π : S →+* T)
    (nil : ∀ u v, π u = 0 → π v = 0 → u * v = 0)
    (x : Fin 4 → S) (c s t : S) (hc : c + c = 1) (hs : π s = 0) (ht : π t = 0)
    (ch : Chart deriv deriv f J K)
    (fix : ∀ u : S, f (const (Fin 4) u) = const (Fin 4) u)
    (iso : pull f J (g (family s)) = g (family t))
    (frame : ∀ i j, π (evalAt x (J i j)) = if i = j then 1 else 0) :
    s = t := by
  have act (u : S) (hu : π u = 0) (i j : Fin 4) :
      evalAt x (J i j) * u = (if i = j then 1 else 0) * u := by
    rw [← sub_eq_zero, ← sub_mul]
    apply nil _ _ _ hu
    rw [map_sub, frame, apply_ite π, map_one, map_zero, sub_self]
  exact point_amplitude x c s t hc ch fix iso (act t ht 2) (fun b i _ ↦ act s hs b i)

theorem dual_at_point (x : Fin 4 → S[ε]) (c a b : S) (hc : c + c = 1)
    {f : Obs S[ε] (Fin 4) →+* Obs S[ε] (Fin 4)}
    {J K : Fin 4 → Fin 4 → Obs S[ε] (Fin 4)}
    (ch : Chart deriv deriv f J K)
    (fix : ∀ u : S[ε], f (const (Fin 4) u) = const (Fin 4) u)
    (iso : pull f J (g (family (inr a))) = g (family (inr b)))
    (frame : ∀ i j, reduce S (evalAt x (J i j)) = if i = j then 1 else 0) :
    a = b := by
  have nil (u v : S[ε]) (hu : reduce S u = 0) (hv : reduce S v = 0) : u * v = 0 := by
    change fst u = 0 at hu
    change fst v = 0 at hv
    apply TrivSqZeroExt.ext
    · rw [fst_mul, hu, zero_mul, fst_zero]
    · rw [DualNumber.snd_mul, hu, hv, zero_mul, mul_zero, zero_add, snd_zero]
  have two : inlHom S S c + inlHom S S c = 1 := by rw [← map_add, hc, map_one]
  have eq := square_zero_at_point (reduce S) nil x _ (inr a) (inr b) two rfl rfl ch fix iso frame
  exact congrArg snd eq

end GR.Wave
