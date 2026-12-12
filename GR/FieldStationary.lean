import GR.PotentialAction

/-!
# Exact field variations detect the current

Test the integrated action against every exact direction dB with the
one-form B zero on the boundary. For invertible constant coupling this
recovers the full source-free inhomogeneous Maxwell equation.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth GR.Variation GR.PerfectPairing
variable {n : ℕ} {U : Domain (Fin (n+1))}

def FieldStationary (g h F : Fin (n+1) → Fin (n+1) → Functions U)
    (half Λ κ ρ : Functions U) : Prop :=
  ∀ (w : Window U) (B : Fin (n+1) → Functions U),
    FixedBoundary w B → (fieldAction w g h F half Λ κ ρ B).snd = 0

theorem current_separates (b : Functions U) (hb : IsUnit b)
    (J : Fin (n+1) → Functions U)
    (law : ∀ (w : Window U) (v : Fin (n+1) → Functions U),
      FixedBoundary w v → w.integrate (b * form J v) = 0) (i : Fin (n+1)) :
    J i = 0 := by
  apply hb.mul_right_eq_zero.mp
  apply Window.test_separates
  intro w
  let v := fun j => if i = j then w.test (b * J i) else 0
  have fixed : FixedBoundary w v := by
    intro x hx j
    by_cases h : i = j
    · rw [show v j = _ from ite_eq_left h]
      exact (w.test_jet _ hx).1
    · rw [show v j = _ from ite_eq_right h,map_zero]
  have eq : form J v = w.test (b * J i) * J i := by simp [form,v,ite_mul]
  have l := law w v fixed
  rw [eq,mul_left_comm] at l
  exact l

variable {g h : Fin (n+1) → Fin (n+1) → Functions U} {half κ ρ : Functions U}

theorem maxwell_field_iff (m : Metric g h) (two : half + half = 1)
    (det : ρ^2 = -(Matrix.of g).det) (ck : ∀ i, Synthetic.diff i κ = 0) (uk : IsUnit κ)
    (F : Fin (n+1) → Fin (n+1) → Functions U) (alt : ∀ i j, F i j = -F j i)
    (Λ : Functions U) :
    (∀ i, fieldCurrent g h F half i = 0) ↔ FieldStationary g h F half Λ κ ρ := by
  constructor
  · intro free w B fixed
    have e : lower g (lower h B) = B := funext (lower_raise m B)
    have z := field_fixed w m two det ck F alt Λ (lower h B) (fixed.lower h)
    simpa only [e,form,free,mul_zero,Finset.sum_const_zero,map_zero] using z
  · intro law
    have uk' : IsUnit (κ+κ) := by
      apply isUnit_of_mul_isUnit_left (y:=half)
      rw [add_mul,← mul_add,two,mul_one]
      exact uk
    apply current_separates _ (uk'.mul (density_unit m det))
    intro w v fixed
    rw [← field_fixed w m two det ck F alt Λ v fixed]
    exact law w _ (fixed.lower g)

theorem coupled_iff (m : Metric g h) (two : half + half = 1)
    (det : ρ^2 = -(Matrix.of g).det) (ck : ∀ i, Synthetic.diff i κ = 0) (uk : IsUnit κ)
    (F : Fin (n+1) → Fin (n+1) → Functions U) (alt : ∀ i j, F i j = -F j i)
    (Λ : Functions U) :
    (Field g h (metricRicci g h half) (maxwellStress g h F half) half Λ κ ∧
      ∀ i, fieldCurrent g h F half i = 0) ↔
    (MetricStationary g h F half Λ κ ρ ∧ FieldStationary g h F half Λ κ ρ) :=
  and_congr (maxwell_metric_iff m two det F alt Λ κ)
    (maxwell_field_iff m two det ck uk F alt Λ)

end GR.Synthetic.Cubical
