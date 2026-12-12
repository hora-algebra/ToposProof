import GR.Amplitude
import Mathlib.RingTheory.Ideal.Span

namespace GR.Wave
open SDG

variable {S : Type} [CommRing S] {f : Obs S (Fin 4) →+* Obs S (Fin 4)}
  {J K : Fin 4 → Fin 4 → Obs S (Fin 4)}

/-- Pullback by an invertible frame over the base can only decrease
the curvature ideal. No injectivity of the map on observables is used. -/
theorem amplitude_dvd (c s t : S) (hc : c + c = 1)
    (ch : Chart deriv deriv f J K)
    (fix : ∀ x : S, f (const (Fin 4) x) = const (Fin 4) x)
    (iso : pull f J (g (family s)) = g (family t)) : s ∣ t := by
  let X := const (Fin 4) s
  have cols (a : Fin 4) : X ∣ ∑ l, J a l * familyR c t l 0 2 0 := by
    rw [wave_transform c s t hc ch fix iso]
    refine Finset.dvd_sum fun b _ => Finset.dvd_sum fun r _ => Finset.dvd_sum fun e _ =>
      dvd_mul_of_dvd_right ?_ _
    simpa only [fix, X] using map_dvd f (curvature_dvd c s a b r e)
  have det : X ∣ familyR c t 2 0 2 0 := by
    have eq : (∑ a, K 2 a * (∑ l, J a l * familyR c t l 0 2 0)) = familyR c t 2 0 2 0 := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, ch.kj]
    rw [← eq]
    exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (cols a) _
  rw [(family_vacuum c t hc 0).2.2.2, dvd_neg] at det
  exact map_dvd (ev (I:=Fin 4) (S:=S) ⟨S, RingHom.id _⟩ (fun _ => 0)) det

/-- The intrinsic principal ideal of this family is preserved by a
two-sided natural coordinate equivalence, including over nilpotent bases. -/
theorem amplitude_ideal (c s t : S) (hc : c + c = 1)
    (G H : Fin 4 → Obs S (Fin 4))
    (hg : ∀ i, substMap G (H i) = coord S i)
    (hh : ∀ i, substMap H (G i) = coord S i)
    (iso : pull (substMap G) (jacobian G) (g (family s)) = g (family t)) :
    Ideal.span ({s} : Set S) = Ideal.span ({t} : Set S) := by
  have rev : pull (substMap H) (jacobian H) (g (family t)) = g (family s) := by
    rw [← iso]
    funext i j
    simp only [pull, map_sum, map_mul, subst_comp,
      show (fun k => substMap H (G k)) = coord S from funext hh, subst_id]
    have eq (x : Fin 4 → Fin 4 → Obs S (Fin 4)) :
        (∑ a, ∑ b, jacobian H a i * jacobian H b j *
          (∑ k, ∑ l, substMap H (jacobian G k a) * substMap H (jacobian G l b) * x k l)) =
        ∑ k, ∑ l, (∑ a, substMap H (jacobian G k a) * jacobian H a i) *
          (∑ b, substMap H (jacobian G l b) * jacobian H b j) * x k l := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      have swap (u : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Obs S (Fin 4)) :
          (∑ a, ∑ b, ∑ k, ∑ l, u a b k l) = ∑ k, ∑ l, ∑ b, ∑ a, u a b k l := by
        calc
          _ = ∑ a, ∑ k, ∑ b, ∑ l, u a b k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k, ∑ a, ∑ l, ∑ b, u a b k l := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [swap]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [eq]
    simp [jacobian_inverse H G hh]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact amplitude_dvd c t s hc (chart_inverse H G hh hg) (fun _ => rfl) rev
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact amplitude_dvd c s t hc (chart_inverse G H hg hh) (fun _ => rfl) iso

end GR.Wave
