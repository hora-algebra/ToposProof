import GR.WaveExample
import GR.WaveBase

/-! A square-zero family of exact vacua, flat on restriction to its base point. -/
namespace GR.Wave
open SDG TrivSqZeroExt
open scoped DualNumber

variable {S : Type} [CommRing S]

def family (s : S) : Obs S (Fin 4) := const (Fin 4) s * profile S

def familyR (c s : S) :=
  curvature deriv (christoffel deriv (g (family s)) (h (family s)) (const (Fin 4) c))

/-- Uniformly in the amplitude, without cancelling it or assuming it invertible. -/
theorem family_vacuum (c s : S) (hc : c + c = 1) (κ : Obs S (Fin 4)) :
    Metric (g (family s)) (h (family s)) ∧ Lorentz (g (family s)) ∧
    Field (g (family s)) (h (family s)) (ricci (familyR c s)) (fun _ _ => 0)
      (const (Fin 4) c) 0 κ ∧ familyR c s 2 0 2 0 = -const (Fin 4) s := by
  have e : const (Fin 4) c + const (Fin 4) c = 1 := by rw [← map_add, hc, map_one]
  have D := partial_deriv (S:=S) (I:=Fin 4)
  have v : deriv 1 (family s) = 0 := by
    simp [family, profile, D.mul, D.sub, deriv_const, deriv_coord]
  have xx : deriv 2 (deriv 2 (family s)) = const (Fin 4) s * (1 + 1) := by
    simp [family, profile, D.mul, D.sub, D.add, deriv_const, deriv_coord]
  have yy : deriv 3 (deriv 3 (family s)) = -(const (Fin 4) s * (1 + 1)) := by
    simp [family, profile, D.mul, D.sub, D.add, D.neg, deriv_const, deriv_coord]
    ring
  refine ⟨metric _, lorentz _ _ e, ?_, ?_⟩
  · rw [familyR, vacuum_iff deriv _ _ D v e κ, lap, xx, yy, add_neg_cancel]
  · rw [familyR, tidal deriv _ _ D v e, xx, mul_comm (const (Fin 4) s), ← mul_assoc,
        mul_add, mul_one, e, one_mul]

theorem flat (c : S) (a b i j : Fin 4) : familyR c 0 a b i j = 0 := by
  have D := partial_deriv (S:=S) (I:=Fin 4)
  rw [familyR, family, map_zero, zero_mul, connection _ _ _ D (D.zero 1)]
  simp [curvature, gamma, D.zero]

def reduce (S : Type) [CommRing S] : S[ε] →+* S :=
  (fstHom S S S).toRingHom

theorem nonzero_eps [Nontrivial S] : const (Fin 4) (ε : S[ε]) ≠ 0 := by
  intro eq
  have ez := congrArg (fun F : Obs S[ε] (Fin 4) =>
    snd (F.val ⟨S[ε], RingHom.id _⟩ (fun _ => 0))) eq
  exact one_ne_zero (α:=S) ez


variable {T : Type} [CommRing T]

theorem family_base (f : S →+* T) (s : S) :
    baseChange (Fin 4) f (family s) = family (f s) := by
  simp only [family, profile, map_mul, map_sub, baseChange_coord, baseChange_const]

theorem metric_base (f : S →+* T) (s : S) (i j : Fin 4) :
    baseChange (Fin 4) f (g (family s) i j) = g (family (f s)) i j := by
  unfold g
  split_ifs <;> simp [family_base]

theorem inverse_base (f : S →+* T) (s : S) (i j : Fin 4) :
    baseChange (Fin 4) f (h (family s) i j) = h (family (f s)) i j := by
  unfold h
  split_ifs <;> simp [family_base]

theorem curvature_base (f : S →+* T) (c s : S) (a b i j : Fin 4) :
    baseChange (Fin 4) f (familyR c s a b i j) = familyR (f c) (f s) a b i j := by
  simp only [familyR, curvature, christoffel, map_add, map_sub, map_mul, map_sum,
    baseChange_const, baseChange_deriv, metric_base, inverse_base]

/-- Over S[ε], an exact Lorentzian vacuum. Its tidal component is nonzero
and square-zero. Under reduction ε ↦ 0, the metric becomes the standard
null-coordinate metric and every component of curvature vanishes. -/
theorem infinitesimal_wave [Nontrivial S] (c : S) (hc : c + c = 1) (κ : Obs S[ε] (Fin 4)) :
    let p := family (ε : S[ε])
    let u := (inlHom S S) c
    let R := familyR u (ε : S[ε])
    let π := baseChange (Fin 4) (reduce S)
    Metric (g p) (h p) ∧ Lorentz (g p) ∧
    Field (g p) (h p) (ricci R) (fun _ _ => 0) (const (Fin 4) u) 0 κ ∧
    R 2 0 2 0 = -const (Fin 4) (ε : S[ε]) ∧ R 2 0 2 0 ≠ 0 ∧
    R 2 0 2 0 * R 2 0 2 0 = 0 ∧
    (∀ i j, π (g p i j) = g 0 i j) ∧ (∀ a b i j, π (R a b i j) = 0) := by
  have he : (inlHom S S) c + (inlHom S S) c = 1 := by rw [← map_add, hc, map_one]
  obtain ⟨m, l, v, tidalUnit⟩ := family_vacuum _ (ε : S[ε]) he κ
  refine ⟨m, l, v, tidalUnit, tidalUnit.trans_ne (neg_ne_zero.mpr nonzero_eps), ?_, ?_, ?_⟩
  · rw [tidalUnit, neg_mul_neg, ← map_mul, DualNumber.eps_mul_eps, map_zero]
  · intro i j
    rw [metric_base, show reduce S ε = 0 from rfl, family, map_zero, zero_mul]
  · intro a b i j
    rw [curvature_base, show reduce S ε = 0 from rfl, flat]

end GR.Wave
