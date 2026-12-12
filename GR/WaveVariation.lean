import GR.Harmonic
import GR.InfinitesimalVariation

/-! For a Brinkmann profile there is a canonical density 1. The value of
the Hilbert density at zero cosmological constant is identically zero on
this ansatz. Arbitrary inverse-metric variations still detect the equation. -/

namespace GR.Wave
open SDG Variation

theorem det_wave {A : Type*} [CommRing A] (H : A) :
    (Matrix.of (g H)).det = -1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, g, Fin.succAbove]

variable {S : Type} [CommRing S]

theorem hilbert_wave_zero (P : Obs S (Fin 3)) (c : S) (hc : c+c=1) :
    let H := liftH P
    let half := const (Fin 4) c
    hilbert deriv (christoffel deriv (g H) (h H) half) (h H) 0 1 = 0 := by
  intro H half
  have e : half + half = 1 := by unfold half; rw [← map_add, hc, map_one]
  have v : deriv 1 H = 0 := liftH_v P
  simp [hilbert, trace, Fin.sum_univ_four, ricci_formula deriv H half partial_deriv v e, h]

/-- Full variations are taken before restricting to wave metrics. -/
theorem harmonic_iff_variation (P : Obs S (Fin 3)) (c : S) (hc : c+c=1)
    (κ : Obs S (Fin 4)) :
    VariationalLaw deriv (g (liftH P)) (h (liftH P)) (fun _ _ => 0) (const _ c) 0 κ 1
      ↔ Harmonic P := by
  have e : const (Fin 4) c + const _ c = 1 := by rw [← map_add, hc, map_one]
  have hd : (1 : Obs S (Fin 4))^2 = -(Matrix.of (g (liftH P))).det := by simp [det_wave]
  exact (field_iff_variation (metric _) partial_deriv e hd 0 κ (fun _ _ => 0)
    (fun _ _ => rfl)).symm.trans (harmonic_iff_vacuum P c hc κ).symm

end GR.Wave
