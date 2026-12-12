import GR.WaveFrame
import GR.Infinitesimal

namespace GR.Wave

open SDG

/-- The quadratic profile x² − y² as an observable on the four-dimensional affine chart. -/
def profile (S : Type) [CommRing S] : Obs S (Fin 4) :=
  coord S 2 * coord S 2 - coord S 3 * coord S 3

theorem synthetic_nonflat_vacuum {S : Type} [CommRing S] [Nontrivial S]
    (c : S) (hc : c + c = 1) (κ : Obs S (Fin 4)) :
    let P := profile S
    let half := const (Fin 4) c
    let R := curvature deriv (christoffel deriv (g P) (h P) half)
    Metric (g P) (h P) ∧ Lorentz (g P) ∧
      Field (g P) (h P) (ricci R) (fun _ _ => 0) half 0 κ ∧
      R 2 0 2 0 = -1 ∧ R 2 0 2 0 ≠ 0 := by
  have e : const (Fin 4) c + const (Fin 4) c = 1 := by rw [← map_add, hc, map_one]
  obtain ⟨hv, ht⟩ := quadratic deriv _ partial_deriv e (coord S 2) (coord S 3)
    (fun i => deriv_coord i 2) (fun i => deriv_coord i 3) κ
  refine ⟨metric _, lorentz _ _ e, hv, ht, ?_⟩
  exact ht.trans_ne (neg_ne_zero.mpr one_ne_zero)

end GR.Wave
