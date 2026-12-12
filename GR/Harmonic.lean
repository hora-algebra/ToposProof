import GR.Specialization

/-! Harmonic profiles form a subfunctor closed under the entire degeneration,
including its noninvertible specializations. -/
namespace GR.Wave
open SDG

variable {S T : Type} [CommRing S] [CommRing T]

def deltaH (P : Obs S (Fin 3)) : Obs S (Fin 3) :=
  deriv 1 (deriv 1 P) + deriv 2 (deriv 2 P)

def Harmonic (P : Obs S (Fin 3)) : Prop := deltaH P = 0

theorem delta_base (f : S →+* T) (P : Obs S (Fin 3)) :
    baseChange _ f (deltaH P) = deltaH (baseChange _ f P) := by
  simp only [deltaH, map_add, baseChange_deriv]

theorem Harmonic.base {P : Obs S (Fin 3)} (hP : Harmonic P) (f : S →+* T) :
    Harmonic (baseChange _ f P) := by
  change deltaH P = 0 at hP
  rw [Harmonic, ← delta_base, hP, map_zero]

theorem harmonic_zero : Harmonic (0 : Obs S (Fin 3)) := by
  simp [Harmonic, deltaH, partial_deriv.zero]

theorem zoom_d (P : Obs S (Fin 3)) (x : Fin 4 → S) (t : S) (a : Fin 3) (ha : a ≠ 0) :
    deriv a (substMap (zoom x t) P) = substMap (zoom x t) (deriv a P) := by
  have D := partial_deriv (S:=S) (I:=Fin 3)
  have J (j : Fin 3) : jacobian (zoom x t) j a = if a = j then 1 else 0 := by
    rw [jacobian, zoom]
    split
    · subst j
      simp [D.add, D.mul, D.sub, deriv_const, deriv_coord, ha]
    · rw [deriv_coord]
  simp [chain_rule, J, ite_mul]

theorem delta_deform (P : Obs S (Fin 3)) (x : Fin 4 → S) (t : S) :
    deltaH (deform P x t) = deform (deltaH P) x t := by
  have D := partial_deriv (S:=S) (I:=Fin 3)
  simp only [deltaH, deform, map_add, mul_add, D.mul, deriv_const, zero_mul, zero_add,
    zoom_d _ _ _ 1 (by decide), zoom_d _ _ _ 2 (by decide)]

theorem Harmonic.deform {P : Obs S (Fin 3)} (hP : Harmonic P) (x : Fin 4 → S) (t : S) :
    Harmonic (Wave.deform P x t) := by
  change deltaH P = 0 at hP
  rw [Harmonic, delta_deform, hP, Wave.deform, map_zero, mul_zero]

theorem lift_deriv_x (P : Obs S (Fin 3)) :
    deriv 2 (liftH P) = liftH (deriv 1 P) := by
  simp [liftH, chain_rule, jacobian, Fin.sum_univ_three, axis, deriv_coord]

theorem lift_deriv_y (P : Obs S (Fin 3)) :
    deriv 3 (liftH P) = liftH (deriv 2 P) := by
  simp [liftH, chain_rule, jacobian, Fin.sum_univ_three, axis, deriv_coord]

theorem lift_injective : Function.Injective (liftH (S:=S)) := by
  let a : Fin 4 → Obs S (Fin 3) := fun i =>
    if i = 0 then coord S 0 else if i = 2 then coord S 1 else coord S 2
  have left (P : Obs S (Fin 3)) : substMap a (liftH P) = P := by
    have e : (fun i => substMap a (coord S (axis i))) = coord S := by
      funext i
      fin_cases i <;> simp [a, axis, subst_coord]
    rw [liftH, subst_comp, e, subst_id]
  exact Function.LeftInverse.injective (show Function.LeftInverse (substMap a) liftH from left)

theorem harmonic_iff_vacuum (P : Obs S (Fin 3)) (c : S) (hc : c+c=1)
    (κ : Obs S (Fin 4)) :
    let H := liftH P
    let half := const (Fin 4) c
    Harmonic P ↔ Field (g H) (h H)
      (ricci (curvature deriv (christoffel deriv (g H) (h H) half)))
      (fun _ _ => 0) half 0 κ := by
  intro H half
  have two : half + half = 1 := by rw [show half = const _ c by rfl, ← map_add, hc, map_one]
  have eq : lap deriv H = liftH (deltaH P) := by
    simp only [lap, H, lift_deriv_x, lift_deriv_y]
    simp only [deltaH, liftH, map_add]
  rw [vacuum_iff _ _ _ partial_deriv (liftH_v P) two κ, eq, Harmonic,
    ← lift_injective.eq_iff (a:=deltaH P) (b:=0), show liftH (0 : Obs S (Fin 3)) = 0 by simp [liftH]]

end GR.Wave
