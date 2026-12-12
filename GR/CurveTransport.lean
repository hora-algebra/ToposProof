import GR.LinearTransport
import GR.GeodesicSpray

/-!
# Transport along an arbitrary smooth curve in a chart

Take the velocity in the first Christoffel slot. A field in the
second slot evolves by a linear equation, globally on the given
interval, including when the curve is not regular.
-/
noncomputable section
namespace GR.Synthetic.Motion
open Set GR.Smooth GR.Evolution
open scoped ContDiff
variable {I : Type} [Fintype I] {U : Domain I} {J : Set ℝ}

structure Curve (U : Domain I) (J : Set ℝ) where
  path : ℝ → Vec I
  maps : MapsTo path J U.carrier
  smooth : ContDiffOn ℝ ∞ path J

variable (Γ : Symbols U) (x : Curve U J)

def Parallel (w : ℝ → Vec I) : Prop :=
  ∀ t ∈ J, HasDerivAt w (force Γ (x.path t) (deriv x.path t) (w t)) t

variable [DecidableEq I]

def elementary (k j : I) : Vec I →L[ℝ] Vec I :=
  (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) k).comp (ContinuousLinearMap.proj j)

def generator (t : ℝ) : Vec I →L[ℝ] Vec I :=
  -(∑ k, ∑ i, ∑ j, (deriv x.path t i * value (Γ k i j) (x.path t)) • elementary k j)

theorem generator_apply (t : ℝ) (w : Vec I) :
    generator Γ x t w = force Γ (x.path t) (deriv x.path t) w := by
  funext k
  simp only [generator,neg_apply,sum_apply,Pi.neg_apply,
    Finset.sum_apply,smul_apply,Pi.smul_apply,smul_eq_mul,elementary,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,ContinuousLinearMap.proj_apply,
    Pi.single_apply,force,PerfectPairing.gram]
  rw [Finset.sum_eq_single k]
  · congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [mul_right_comm]
  · intro l _ h
    simp [Ne.symm h]
  · simp

variable (o : IsOpen J)

include o in
theorem generator_smooth : ContDiffOn ℝ ∞ (generator Γ x) J := by
  have v := ((contDiffOn_infty_iff_deriv_of_isOpen o).mp x.smooth).2
  exact (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((contDiffOn_pi.mp v i).mul ((value_smooth (Γ k i j)).comp x.smooth x.maps)).smul
      (contDiffOn_const (c := elementary k j))).neg

theorem parallel_iff (w : ℝ → Vec I) :
    Parallel Γ x w ↔ ∀ t ∈ J, HasDerivAt w (generator Γ x t (w t)) t := by
  simp only [Parallel,generator_apply]

variable {Γ x} {w u : ℝ → Vec I}

include o in
theorem Parallel.smooth (h : Parallel Γ x w) : ContDiffOn ℝ ∞ w J :=
  evolution_smooth o (linear_smooth (generator_smooth Γ x o)) ((parallel_iff Γ x w).mp h)

variable (c : IsPreconnected J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)

include o c ha in
theorem Parallel.unique (h : Parallel Γ x w) (k : Parallel Γ x u) (e : w a = u a) : EqOn w u J :=
  linear_unique o (generator_smooth Γ x o) c ha e
    ((parallel_iff Γ x w).mp h) ((parallel_iff Γ x u).mp k)

variable (Γ x)

include o c ha in
theorem parallel_exists (q : Vec I) : ∃ w, w a = q ∧ Parallel Γ x w :=
  ⟨_,evolve_start o (generator_smooth Γ x o) c ha q,
    (parallel_iff Γ x _).mpr (evolve_law o (generator_smooth Γ x o) c ha q)⟩

def transport : Vec I ≃ₗ[ℝ] Vec I := transition o (generator_smooth Γ x o) c ha hb

include hb in
theorem transport_spec (h : Parallel Γ x w) :
    transport Γ x o c ha hb (w a) = w b :=
  evolve_value o (generator_smooth Γ x o) c ha hb _ rfl ((parallel_iff Γ x w).mp h)

end GR.Synthetic.Motion
