import GR.Boost
import GR.Point

/-! Explicit representatives for signed unit squares. -/

namespace GR.Wave
open SDG

variable {S : Type} [CommRing S]

/-- Polynomial coordinate equivalence of two members of the quadratic family.
The marked origin is not required to be preserved. -/
def WaveIso (s t : S) : Prop :=
  ∃ G H : Fin 4 → Obs S (Fin 4),
    (∀ i, substMap G (H i) = coord S i) ∧
    (∀ i, substMap H (G i) = coord S i) ∧
    pull (substMap G) (jacobian G) (g (family s)) = g (family t)

/-- The two signs correspond to keeping or exchanging the transverse axes. -/
def SignedSquare (s t : S) : Prop :=
  ∃ u : Sˣ, t = (u:S)^2 * s ∨ t = -((u:S)^2 * s)

def exchangeBoost (u : Sˣ) (a : Fin 4) : Obs S (Fin 4) :=
  if a = 0 then const _ (u:S) * coord S 0 else
  if a = 1 then const _ (↑u⁻¹:S) * coord S 1 else
  if a = 2 then coord S 3 else coord S 2

private theorem sub_c (G : Fin 4 → Obs S (Fin 4)) (r : S) :
    substMap G (const _ r) = const _ r := rfl

theorem exchange_inverse (u : Sˣ) (i : Fin 4) :
    substMap (exchangeBoost u) (exchangeBoost u⁻¹ i) = coord S i := by
  fin_cases i <;> simp [exchangeBoost, sub_c, subst_coord, ← mul_assoc]
  all_goals rw [← map_mul]; simp

private theorem exchange_profile (s : S) (u : Sˣ) :
    substMap (exchangeBoost u) (family s) = -(family s) := by
  simp only [family, profile, map_mul, map_sub, sub_c, subst_coord]
  simp [exchangeBoost]
  ring

set_option maxHeartbeats 1500000 in
theorem exchange_pull (s : S) (u : Sˣ) :
    pull (substMap (exchangeBoost u)) (jacobian (exchangeBoost u)) (g (family s)) =
      g (family (-((u:S)^2 * s))) := by
  have D := partial_deriv (S:=S) (I:=Fin 4)
  have j (a i : Fin 4) : jacobian (exchangeBoost u) a i =
      if a = 0 then (if i = 0 then const _ (u:S) else 0) else
      if a = 1 then (if i = 1 then const _ (↑u⁻¹:S) else 0) else
      if a = 2 then (if i = 3 then 1 else 0) else (if i = 2 then 1 else 0) := by
    fin_cases a <;> simp [jacobian, exchangeBoost, D.mul, deriv_const, deriv_coord, mul_ite]
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [pull, Fin.sum_univ_four, g, j, exchange_profile, ← map_mul]
  simp [family, pow_two, mul_assoc]

theorem SignedSquare.isometry {s t : S} (h : SignedSquare s t) : WaveIso s t := by
  obtain ⟨u, rfl | rfl⟩ := h
  · obtain ⟨G, H, hg, hh, iso, _⟩ := boost_exists s u 0
    exact ⟨G, H, hg, hh, iso⟩
  · refine ⟨exchangeBoost u, exchangeBoost u⁻¹, exchange_inverse u, ?_, exchange_pull s u⟩
    simpa only [inv_inv] using exchange_inverse u⁻¹

end GR.Wave
