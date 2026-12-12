import GR.SyntheticChart
import GR.WaveVSI
import GR.WaveFlat

namespace GR.Wave
open SDG

variable {S : Type} [CommRing S]

theorem reflect_const {s t : S} (eq : const (Fin 4) s = const (Fin 4) t) : s = t :=
  const_injective _ eq

/-- Every component belongs to the ideal cut out by the amplitude. -/
theorem curvature_dvd (c s : S) (a b i j : Fin 4) :
    const (Fin 4) s ∣ familyR c s a b i j := by
  have D := partial_deriv (S:=S) (I:=Fin 4)
  have v : deriv 1 (family s) = 0 := by
    simp [family, profile, D.mul, D.sub, deriv_const, deriv_coord]
  have dd (i : Fin 4) {u : Obs S (Fin 4)} (hu : const (Fin 4) s ∣ u) :
      const (Fin 4) s ∣ deriv i u := by
    obtain ⟨q, rfl⟩ := hu
    rw [D.mul, deriv_const, zero_mul, zero_add]
    exact dvd_mul_right _ _
  have dg (x y z : Fin 4) : const (Fin 4) s ∣ gamma deriv (family s) (const (Fin 4) c) x y z := by
    have step (l : Fin 4) : const (Fin 4) s ∣ const (Fin 4) c * deriv l (family s) :=
      dvd_mul_of_dvd_right (dd l (dvd_mul_right _ _)) _
    unfold gamma
    split_ifs <;> first | apply step | rw [dvd_neg]; apply step | exact dvd_zero _
  rw [familyR, connection _ _ _ D v, curvature]
  exact dvd_add (dvd_sub (dd i (dg _ _ _)) (dd j (dg _ _ _)))
    (Finset.dvd_sum fun k _ => dvd_sub (dvd_mul_of_dvd_left (dg _ _ _) _)
      (dvd_mul_of_dvd_left (dg _ _ _) _))

private theorem unique_inverse {A I : Type*} [CommRing A] [Fintype I] [DecidableEq I]
    {G U V : I → I → A} (m : Metric G U) (n : Metric G V) : U = V := by
  funext i j
  have E := raise_lower m (fun a => V a j) i
  simpa [n.inv] using E

variable {f : Obs S (Fin 4) →+* Obs S (Fin 4)} {J K : Fin 4 → Fin 4 → Obs S (Fin 4)}

theorem wave_transform (c s t : S) (hc : c + c = 1)
    (ch : Chart deriv deriv f J K)
    (fix : ∀ x : S, f (const (Fin 4) x) = const (Fin 4) x)
    (iso : pull f J (g (family s)) = g (family t)) (a p i j : Fin 4) :
    ∑ l, J a l * familyR c t l p i j =
    ∑ b, ∑ r, ∑ e, J b p * J r i * J e j * f (familyR c s a b r e) := by
  have m := metric (family s)
  have n := metric_chart ch m
  have two : const (Fin 4) c + const (Fin 4) c = 1 := by rw [← map_add, hc, map_one]
  have tr := christoffel_chart ch partial_deriv m n two
  rw [iso] at n
  rw [iso, unique_inverse n (metric _), fix] at tr
  exact curvature_chart ch partial_deriv tr a p i j
end GR.Wave
