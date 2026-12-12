import GR.HilbertAction

/-!
# Polynomial tests that fix the first boundary jet

Multiply a test by the square of the product of all face equations.
Its first jet vanishes at the boundary, and the multiplier is strictly
positive throughout the interior. Testing against the residual itself
allows localization without a distribution theory.
-/
noncomputable section
namespace GR.Synthetic.Cubical.Window
open GR.Smooth
variable {n : ℕ} {U : Domain (Fin (n+1))} (w : Window U)

def barrier : Functions U :=
  smoothEquiv U (∏ i, (coord U i - C U (w.lo i)) * (C U (w.hi i) - coord U i))

theorem barrier_value (x : Point U) :
    sample x w.barrier = ∏ i, (x.val i - w.lo i) * (w.hi i - x.val i) := by
  unfold barrier
  change eval x ((smoothEquiv U).symm (smoothEquiv U _)) = _
  rw [RingEquiv.symm_apply_apply,map_prod]
  simp only [map_mul,map_sub]
  rfl

theorem barrier_boundary {x : Point U} (hx : w.OnBoundary x) : sample x w.barrier = 0 := by
  obtain ⟨i,e⟩ := hx.2
  rw [barrier_value]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases e with e | e <;> simp [e]

theorem barrier_pos {x : Point U} (hx : w.Interior x) : 0 < sample x w.barrier := by
  rw [barrier_value]
  exact Finset.prod_pos fun i _ => mul_pos (sub_pos.mpr (hx i).1) (sub_pos.mpr (hx i).2)

def test (r : Functions U) : Functions U := w.barrier ^ 2 * r

theorem test_jet (r : Functions U) {x : Point U} (hx : w.OnBoundary x) :
    sample x (w.test r) = 0 ∧ ∀ i, sample x (Synthetic.diff i (w.test r)) = 0 := by
  have e := w.barrier_boundary hx
  constructor
  · rw [test,map_mul,map_pow,e,zero_pow (by decide : 2 ≠ 0),zero_mul]
  · intro i
    simp only [test,pow_two,diff_partial.mul,map_add,map_mul,e,zero_mul,mul_zero,add_zero]

theorem fixed_test (r : Functions U) (H : Fin (n+1) → Fin (n+1) → Functions U) :
    FixedJet w (fun i j => w.test r * H i j) := by
  intro x hx
  obtain ⟨v,d⟩ := w.test_jet r hx
  constructor
  · intro i j
    rw [map_mul,v,zero_mul]
  · intro a i j
    rw [diff_partial.mul,map_add,map_mul,map_mul,d,v,zero_mul,zero_mul,zero_add]

theorem test_separates (r : Functions U) (zero : ∀ w : Window U, w.integrate (w.test r * r) = 0) :
    r = 0 := by
  apply sample_ext
  intro x
  rw [map_zero]
  by_contra h
  obtain ⟨v,hx⟩ := around x
  have e (y : Point U) :
      sample y (v.test r * r) = (sample y v.barrier * sample y r)^2 := by
    rw [test,map_mul,map_mul,map_pow]
    ring
  have p := positive hx (v.test r * r)
    (fun y _ => by rw [e]; exact sq_nonneg _)
    (by rw [e]; exact pow_ne_zero _ (mul_ne_zero (v.barrier_pos hx).ne' h))
  exact p.ne' (zero v)

end GR.Synthetic.Cubical.Window
