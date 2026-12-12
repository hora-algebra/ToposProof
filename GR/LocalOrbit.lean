import GR.AmplitudeTransport
import GR.SignedBoost
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Polynomial isometry orbits of the constant-amplitude family

The sign comes from an exchange of the two transverse axes. The proof
uses only the action on a cyclic ideal, so it applies to nonreduced
local rings, including infinitesimal extensions of a field.
-/
namespace GR.Wave
open SDG

variable {S : Type} [CommRing S] {s t l w x y : S}

/-- The amplitude ideal and four entries at any chosen point. -/
theorem WaveIso.data (h : WaveIso s t) (c : S) (hc : c+c=1) (p : Fin 4 → S) :
    s ∣ t ∧ t ∣ s ∧ ∃ l w x y : S, LineData s t l w x y := by
  obtain ⟨G,H,hg,hh,iso⟩ := h
  have ch := chart_inverse G H hg hh
  have back := reverse_dvd c s t hc G H hg hh iso
  exact ⟨amplitude_dvd c s t hc ch (fun _ => rfl) iso, back,
    _, _, _, _, line_data p c s t hc back ch (fun _ => rfl) iso⟩

private theorem zero_case (h : s ∣ t) (hs : s = 0) : SignedSquare s t := by
  subst s
  rw [zero_dvd_iff] at h
  exact ⟨1, Or.inl (by simp [h])⟩

private theorem factor_of_sign (back : t ∣ s)
    (e : t = l^2 * s ∨ t = -(l^2 * s)) : ∃ k, (l * k) * s = s := by
  obtain ⟨q,hq⟩ := back
  rcases e with e | e
  · exact ⟨l * q, by rw [e] at hq; linear_combination -hq⟩
  · exact ⟨-(l * q), by rw [e] at hq; linear_combination -hq⟩

private theorem unit_on_ideal [IsLocalRing S] {r : S} (hs : s ≠ 0)
    (e : r * s = s) : IsUnit r := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self r with h | h
  · exact h
  · exact (hs (h.mul_right_eq_zero.mp (by rw [sub_mul, one_mul, e, sub_self]))).elim

theorem LineData.local_sign [IsLocalRing S] (d : LineData s t l w x y) (hs : s ≠ 0) :
    t = l^2 * s ∨ t = -(l^2 * s) := by
  have norm := unit_on_ideal hs d.norm
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add norm with hx | hy
  · have ux := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hx
    exact Or.inl (sub_eq_zero.mp (ux.mul_right_eq_zero.mp d.plus))
  · have uy := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hy
    exact Or.inr (eq_neg_of_add_eq_zero_left (uy.mul_right_eq_zero.mp d.minus))

theorem LineData.signed_local [IsLocalRing S] (d : LineData s t l w x y)
    (fwd : s ∣ t) (back : t ∣ s) : SignedSquare s t := by
  by_cases hs : s = 0
  · exact zero_case fwd hs
  have e := d.local_sign hs
  obtain ⟨k, hk⟩ := factor_of_sign back e
  obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_left (unit_on_ideal hs hk)
  exact ⟨u, by rw [hu]; exact e⟩

theorem LineData.signed_domain [IsDomain S] (d : LineData s t l w x y)
    (fwd : s ∣ t) (back : t ∣ s) : SignedSquare s t := by
  by_cases hs : s = 0
  · exact zero_case fwd hs
  have e : t = l^2 * s ∨ t = -(l^2 * s) := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hz
        have n := d.norm
        simp [hx, hz] at n
        exact hs n.symm
      exact Or.inr (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp d.minus).resolve_left hy))
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp d.plus).resolve_left hx))
  obtain ⟨k, hk⟩ := factor_of_sign back e
  have hl : l * k = 1 := mul_right_cancel₀ hs (hk.trans (one_mul s).symm)
  obtain ⟨u, hu⟩ := IsUnit.of_mul_eq_one k hl
  exact ⟨u, by rw [hu]; exact e⟩

/-- No reducedness, residue-field size or Henselian hypothesis is used. -/
theorem local_orbit_iff [IsLocalRing S] (c : S) (hc : c+c=1) (s t : S) :
    WaveIso s t ↔ SignedSquare s t := by
  refine ⟨fun h => ?_, SignedSquare.isometry⟩
  obtain ⟨fwd, back, l, w, x, y, d⟩ := h.data c hc 0
  exact d.signed_local fwd back

/-- The same classification holds over domains, even when they are not local. -/
theorem domain_orbit_iff [IsDomain S] (c : S) (hc : c+c=1) (s t : S) :
    WaveIso s t ↔ SignedSquare s t := by
  refine ⟨fun h => ?_, SignedSquare.isometry⟩
  obtain ⟨fwd, back, l, w, x, y, d⟩ := h.data c hc 0
  exact d.signed_domain fwd back

end GR.Wave
