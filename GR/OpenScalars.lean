import GR.OpenLorentz

/-!
# Natural scalars for explicit metrics

Coordinates, real constants, and division by nowhere-zero functions.
Only the real points enter the side condition for division. The product
identity and derivative formula hold in the natural function ring.
-/
noncomputable section
namespace GR.Synthetic.Patch
open GR.Smooth Cubical
variable {n : ℕ} {U : Domain (Fin n)}

def real (U : Domain (Fin n)) : ℝ →+* Functions U :=
  (smoothEquiv U).toRingHom.comp (C U)

def X (U : Domain (Fin n)) (i : Fin n) : Functions U := smoothEquiv U (coord U i)

theorem sample_smooth (x : Point U) (f : Fn U) :
    sample x (smoothEquiv U f) = eval x f :=
  congrArg (eval x) ((smoothEquiv U).symm_apply_apply f)

theorem sample_real (x : Point U) (r : ℝ) : sample x (real U r) = r :=
  sample_smooth x (C U r)

theorem sample_half (x : Point U) : sample x (half (openSpace U)) = 1/2 := by
  have e := congrArg (sample x) (half_add (openSpace U))
  rw [map_add,map_one] at e
  linarith

theorem sample_X (x : Point U) (i : Fin n) : sample x (X U i) = x.val i :=
  sample_smooth x (coord U i)

theorem d_real (i : Fin n) (r : ℝ) : Synthetic.diff i (real U r) = 0 := by
  change Synthetic.diff i (smoothEquiv U (C U r)) = _
  rw [diff_eq,d_const,map_zero]

theorem d_X (i j : Fin n) : Synthetic.diff i (X U j) = if i = j then 1 else 0 := by
  rw [X,diff_eq,d_coord]
  split <;> simp

theorem d_half (i : Fin n) : Synthetic.diff i (half (openSpace U)) = 0 :=
  diff_partial.half (half_add _) _

def recip (f : Functions U) (h : ∀ x : Point U, sample x f ≠ 0) : Functions U :=
  smoothEquiv U (mk U (fun y => (readout f y)⁻¹) ((readout_smooth f).inv
    (fun y hy => by rw [readout_at f ⟨y,hy⟩]; exact h _)))

theorem sample_recip (x : Point U) (f : Functions U) (h) :
    sample x (recip f h) = (sample x f)⁻¹ := by
  rw [recip, sample_smooth]
  exact congrArg Inv.inv (readout_at _ _)

theorem mul_recip (f : Functions U) (h) : f * recip f h = 1 := by
  apply sample_ext
  intro x
  rw [map_mul,sample_recip,map_one,mul_inv_cancel₀ (h x)]

theorem d_inverse (i : Fin n) {f g : Functions U} (e : f * g = 1) :
    Synthetic.diff i g = -g * g * Synthetic.diff i f := by
  have k := diff_partial.mul i f g
  rw [e,diff_partial.one] at k
  calc
    _ = g * (Synthetic.diff i f * g + f * Synthetic.diff i g) -
      g * g * Synthetic.diff i f := by rw [mul_add, ← mul_assoc g f, mul_comm g f, e]; ring
    _ = _ := by rw [← k, mul_zero]; ring

theorem d_recip (i : Fin n) (f : Functions U) (h) :
    Synthetic.diff i (recip f h) = -recip f h * recip f h * Synthetic.diff i f :=
  d_inverse i (mul_recip _ _)

end GR.Synthetic.Patch
