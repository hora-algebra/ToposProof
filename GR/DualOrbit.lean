import GR.LocalOrbit

/-! Isometry on the first infinitesimal neighbourhood of the flat profile. -/

namespace GR.Wave
open SDG TrivSqZeroExt
open scoped DualNumber

variable {S : Type} [CommRing S] {a b : S}

private theorem inr_dvd_snd (h : (inr a : S[ε]) ∣ inr b) : a ∣ b := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q.fst, ?_⟩
  simpa only [DualNumber.snd_mul, fst_inr, snd_inr, zero_mul, zero_add] using congrArg snd hq

theorem LineData.reduce_dual {l w x y : S[ε]}
    (d : LineData (inr a) (inr b) l w x y) : LineData a b l.fst w.fst x.fst y.fst := by
  constructor
  · simpa [DualNumber.snd_mul] using congrArg snd d.null
  · simpa [DualNumber.snd_mul] using congrArg snd d.norm
  · simpa [DualNumber.snd_mul] using congrArg snd d.plus
  · simpa [DualNumber.snd_mul] using congrArg snd d.minus

theorem SignedSquare.dual (h : SignedSquare a b) : WaveIso (inr a : S[ε]) (inr b) := by
  obtain ⟨u, hu⟩ := h
  apply SignedSquare.isometry
  let v := Units.map (inlHom S S).toMonoidHom u
  have hv : fst (v : S[ε]) = (u : S) := rfl
  refine ⟨v, ?_⟩
  rcases hu with h | h
  · left
    apply TrivSqZeroExt.ext <;> simp [hv, h]
  · right
    apply TrivSqZeroExt.ext <;> simp [hv, h]

theorem dual_line_data (c : S) (hc : c+c=1)
    (h : WaveIso (inr a : S[ε]) (inr b)) :
    a ∣ b ∧ b ∣ a ∧ ∃ l w x y : S, LineData a b l w x y := by
  have two : inlHom S S c + inlHom S S c = 1 := by rw [← map_add, hc, map_one]
  obtain ⟨fwd,back,_,_,_,_,d⟩ := h.data _ two 0
  exact ⟨inr_dvd_snd fwd, inr_dvd_snd back, _, _, _, _, d.reduce_dual⟩

/-- No assumption of a fixed frame. The sign and unit are in the base. -/
theorem dual_domain_iff [IsDomain S] (c : S) (hc : c+c=1) (a b : S) :
    WaveIso (inr a : S[ε]) (inr b) ↔ SignedSquare a b := by
  refine ⟨fun h => ?_, SignedSquare.dual⟩
  obtain ⟨fwd, back, _, _, _, _, d⟩ := dual_line_data c hc h
  exact d.signed_domain fwd back

theorem dual_local_iff [IsLocalRing S] (c : S) (hc : c+c=1) (a b : S) :
    WaveIso (inr a : S[ε]) (inr b) ↔ SignedSquare a b := by
  refine ⟨fun h => ?_, SignedSquare.dual⟩
  obtain ⟨fwd, back, _, _, _, _, d⟩ := dual_line_data c hc h
  exact d.signed_local fwd back

/-- Two reduced diagonal entries suffice for a two-sided equivalence. -/
theorem dual_two_entries (p : Fin 4 → S[ε]) (c a b : S) (hc : c+c=1)
    (G H : Fin 4 → Obs S[ε] (Fin 4))
    (hg : ∀ i, substMap G (H i) = coord S[ε] i)
    (hh : ∀ i, substMap H (G i) = coord S[ε] i)
    (iso : pull (substMap G) (jacobian G) (g (family (inr a))) = g (family (inr b)))
    (hu : reduce S (evalAt p (jacobian G 0 0)) = 1)
    (hx : reduce S (evalAt p (jacobian G 2 2)) = 1) : a = b := by
  have two : inlHom S S c + inlHom S S c = 1 := by rw [← map_add, hc, map_one]
  have back := reverse_dvd _ _ _ two G H hg hh iso
  have d := line_data p _ _ _ two back (chart_inverse G H hg hh) (fun _ => rfl) iso
  have e := d.reduce_dual.plus
  change fst _ = 1 at hu hx
  rw [hu, hx, one_pow, one_mul, one_mul, sub_eq_zero] at e
  exact e.symm

end GR.Wave
