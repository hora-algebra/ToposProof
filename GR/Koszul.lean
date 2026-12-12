import GR.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Levi-Civita coefficients in a commuting coordinate frame.

The argument is pointwise. It needs the values of the metric and its formal
partial derivatives, but no cancellation by a nonzero scalar, no Leibniz
rule, and no hypothesis that the ring is reduced.
-/

namespace GR

variable {A : Type*} {I : Type*} [CommRing A] [Fintype I] [DecidableEq I]
variable {g h : I → I → A} {Γ : I → I → I → A} {d : I → A → A} {half : A}

/-- Composition of lowering and raising, valid over the coefficient ring. -/
theorem lower_raise (m : Metric g h) (u : I → A) (k : I) :
    ∑ a, g k a * (∑ b, h a b * u b) = u k := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, m.inv]
  simp

theorem raise_lower (m : Metric g h) (u : I → A) (k : I) :
    ∑ a, h k a * (∑ b, g a b * u b) = u k := by
  have rev : Metric h g := by
    refine ⟨m.invSymm, m.symm, ?_⟩
    intro i j
    calc
      _ = ∑ k, g j k * h k i := by
        apply Finset.sum_congr rfl
        intro k _
        rw [m.invSymm i k, m.symm k j, mul_comm]
      _ = _ := by simp only [m.inv j i, eq_comm (a := j) (b := i)]
  exact lower_raise rev u k

/-- First-kind coefficients, with the lowered output index last. -/
def firstKind (g : I → I → A) (Γ : I → I → I → A) (i j k : I) : A :=
  ∑ a, g k a * Γ a i j

theorem compatible_iff_firstKind (m : Metric g h) :
    Compatible d g Γ ↔ ∀ i j k, d i (g j k) = firstKind g Γ i j k + firstKind g Γ i k j := by
  have eq (i j k : I) :
      ∑ a, (Γ a i j * g a k + Γ a i k * g j a) = firstKind g Γ i j k + firstKind g Γ i k j := by
    unfold firstKind
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [m.symm a k, mul_comm (Γ a i j), mul_comm (Γ a i k)]
  simp only [Compatible, eq]

theorem firstKind_christoffel (m : Metric g h) (d : I → A → A) (half : A) (i j k : I) :
    firstKind g (christoffel d g h half) i j k =
      half * (d i (g j k) + d j (g i k) - d k (g i j)) := by
  exact lower_raise m (fun b ↦ half * (d i (g j b) + d j (g i b) - d b (g i j))) k

theorem christoffel_torsionFree (m : Metric g h) (d : I → A → A) (half : A) :
    TorsionFree (christoffel d g h half) := by
  intro a i j
  unfold christoffel
  rw [m.symm i j]
  apply Finset.sum_congr rfl
  intro k _
  rw [add_comm (d i (g j k))]

theorem christoffel_compatible (m : Metric g h) (d : I → A → A) (two : half + half = 1) :
    Compatible d g (christoffel d g h half) := by
  rw [compatible_iff_firstKind m]
  intro i j k
  rw [firstKind_christoffel m, firstKind_christoffel m, m.symm k j]
  calc
    _ = (half + half) * d i (g j k) := by rw [two, one_mul]
    _ = _ := by ring

/-- Polarization of metric compatibility for a symmetric connection. -/
theorem koszul (m : Metric g h) (two : half + half = 1)
    (tf : TorsionFree Γ) (c : Compatible d g Γ) (i j k : I) :
    firstKind g Γ i j k = half * (d i (g j k) + d j (g i k) - d k (g i j)) := by
  have s (p q r : I) : firstKind g Γ p q r = firstKind g Γ q p r := by
    unfold firstKind
    simp_rw [tf _ p q]
  have e := (compatible_iff_firstKind m).mp c
  rw [e i j k, e j i k, e k i j, s j i k, s k i j, s k j i]
  calc
    _ = (half + half) * firstKind g Γ i j k := by rw [two, one_mul]
    _ = _ := by ring

theorem christoffel_unique (m : Metric g h) (two : half + half = 1)
    (tf : TorsionFree Γ) (c : Compatible d g Γ) :
    Γ = christoffel d g h half := by
  funext a i j
  unfold christoffel
  simp_rw [← koszul m two tf c i j]
  exact (raise_lower m (fun b ↦ Γ b i j) a).symm

theorem leviCivita (m : Metric g h) (d : I → A → A) (two : half + half = 1) :
    ∃! Γ, TorsionFree Γ ∧ Compatible d g Γ :=
  ⟨christoffel d g h half,
    ⟨christoffel_torsionFree m d half, christoffel_compatible m d two⟩,
    fun _ p ↦ christoffel_unique m two p.1 p.2⟩

end GR
