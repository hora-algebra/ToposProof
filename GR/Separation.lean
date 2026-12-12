import GR.DualOrbit
import GR.VacuumScalar
import Mathlib.Algebra.Field.ZMod

/-! A nonseparation example on the dual numbers over the field of five elements. -/
namespace GR.Wave
open SDG TrivSqZeroExt
open scoped DualNumber

variable {S : Type} [CommRing S]

def quadraticP (s : S) : Obs S (Fin 3) :=
  const _ s * (coord S 1 * coord S 1 - coord S 2 * coord S 2)

theorem lift_quadraticP (s : S) : liftH (quadraticP s) = family s := by
  simp only [liftH, quadraticP, map_mul, map_sub, subst_coord]
  rfl

theorem harmonic_quadraticP (s : S) : Harmonic (quadraticP s) := by
  have D := partial_deriv (S:=S) (I:=Fin 3)
  simp [Harmonic, deltaH, quadraticP, D.mul, D.add, D.sub, D.neg,
    deriv_const, deriv_coord]
  ring

/-- Even recording the amplitude ideal in addition to all natural scalars
fails to separate these exact infinitesimal vacua. -/
theorem five_nonseparation :
    let A := (ZMod 5)[ε]
    let s : A := inr (1 : ZMod 5)
    let t : A := inr (2 : ZMod 5)
    Ideal.span ({s} : Set A) = Ideal.span ({t} : Set A) ∧
    ¬ WaveIso s t ∧
    ∀ (R : Type) [CommRing R] (i : R →+* A) (F : VacuumScalar R) (p q : Fin 4 → A),
      F.value i (quadraticP s) p (harmonic_quadraticP s) =
      F.value i (quadraticP t) q (harmonic_quadraticP t) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨(inl (3 : ZMod 5) : (ZMod 5)[ε]), ?_⟩
      apply TrivSqZeroExt.ext <;> decide
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨(inl (2 : ZMod 5) : (ZMod 5)[ε]), ?_⟩
      apply TrivSqZeroExt.ext <;> decide
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [dual_domain_iff (3 : ZMod 5) (by decide)]
    rintro ⟨u,hu⟩
    have excluded : ∀ z : ZMod 5, ¬ ((2 : ZMod 5) = z^2 * 1 ∨ 2 = -(z^2 * 1)) := by
      intro z
      fin_cases z <;> decide
    exact excluded u hu
  · intro R _ i F p q
    exact (F.constant i _ p _).trans (F.constant i _ q _).symm

end GR.Wave
