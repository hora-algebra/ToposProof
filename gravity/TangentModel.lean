import gravity.Scalar
import gravity.FanMaps
import gravity.TangentSyntax

/-! Maps of the finite-fan theory. Only the three gluing and separation
laws need hypotheses on the space. -/
namespace ToposProof.Gravity.Tangent
open GR.Synthetic GR.Synthetic.Formal Base Model ToposProof.Gravity.Fans
noncomputable section

variable (X : Space.{0})

abbrev points : Sheaf := ⟨complete X, complete_sheaf X⟩

abbrev model : Model E := ⟨fun
  | 0 => delta
  | 1 => points X
  | 2 => line
  | 3 => fan 2
  | _ => fan 3⟩

abbrev d := Ty.atom 0
abbrev m := Ty.atom 1
abbrev r := Ty.atom 2
abbrev f := Ty.atom 3
abbrev g := Ty.atom 4

def ops : (model X).Env ctx E.one :=
  ((model X).taut []).cons (a := r) zero
  |>.cons (a := .arr r (.arr d d)) (named₂ scale)
  |>.cons (a := .arr f g) (named (face ![some 0,some 1,some 1]))
  |>.cons (a := .arr f g) (named (face ![some 0,some 0,some 1]))
  |>.cons (a := .arr g d) (named (project 2))
  |>.cons (a := .arr g d) (named (project 1))
  |>.cons (a := .arr g d) (named (project 0))
  |>.cons (a := .arr f d) (named (project 1))
  |>.cons (a := .arr f d) (named (project 0))
  |>.cons (a := r) unit
  |>.cons (a := d) originD
  |>.cons (a := .arr r r) (named negate)
  |>.cons (a := .arr r (.arr r r)) (named₂ times)
  |>.cons (a := .arr r (.arr r (.arr f d))) (named₃ linear)
  |>.cons (a := .arr d r) (named inc)
  |>.cons (a := .arr f g) (named (face ![some 0,some 1,none]))
  |>.cons (a := .arr f f) (named (face ![some 1,some 0]))
  |>.cons (a := .arr d g) (named (diagonal 3))
  |>.cons (a := .arr d f) (named (diagonal 2))
  |>.cons (a := .arr r (.arr f f)) (named₂ (both 2))
  |>.cons (a := .arr f g) (named (face ![none,some 0,some 1]))
  |>.cons (a := .arr d g) (named (Fans.axis 2))
  |>.cons (a := .arr d g) (named (Fans.axis 1))
  |>.cons (a := .arr d g) (named (Fans.axis 0))
  |>.cons (a := .arr d f) (named (Fans.axis 1))
  |>.cons (a := .arr d f) (named (Fans.axis 0))
  |>.cons (a := .arr r (.arr r r)) (named₂ plus)

abbrev Law (p : Form ctx) := Holds (eval p (ops X))

theorem kl_valid : Law X law_KL := Scalar.kl_valid
theorem covers_valid : Law X law_covers := Scalar.covers_valid
theorem square_valid : Law X law_square_zero := Scalar.square_valid
theorem monic_valid : Law X law_monic := Scalar.monic_valid
theorem add_assoc_valid : Law X law_add_assoc := Scalar.add_assoc_valid

theorem add_comm_valid : Law X law_add_comm := Scalar.add_comm_valid
theorem add_neg_valid : Law X law_add_neg := Scalar.add_neg_valid
theorem add_zero_valid : Law X law_add_zero := Scalar.add_zero_valid
theorem dist_valid : Law X law_dist := Scalar.dist_valid
theorem mul_assoc_valid : Law X law_mul_assoc := Scalar.mul_assoc_valid
theorem mul_comm_valid : Law X law_mul_comm := Scalar.mul_comm_valid
theorem mul_one_valid : Law X law_mul_one := Scalar.mul_one_valid

private theorem along_axis {n : ℕ} (i j : Fin n) (A : Stage) (x : Delta.obj A) :
    (project j).app ((Fans.axis i).app x) = if i = j then x else origin A := by
  apply inc_injective
  change value j ((Fans.axis i).app x) = _
  rw [axis_value]
  split <;> rfl

theorem ax21_1_valid : Law X law_ax21_1 := by
  simp only [Law, law_ax21_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (0 : Fin 2) 0 A x

theorem ax21_2_valid : Law X law_ax21_2 := by
  simp only [Law, law_ax21_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (0 : Fin 2) 1 A x

theorem ax22_1_valid : Law X law_ax22_1 := by
  simp only [Law, law_ax22_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (1 : Fin 2) 0 A x

theorem ax22_2_valid : Law X law_ax22_2 := by
  simp only [Law, law_ax22_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (1 : Fin 2) 1 A x

theorem ax31_1_valid : Law X law_ax31_1 := by
  simp only [Law, law_ax31_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (0 : Fin 3) 0 A x

theorem ax31_2_valid : Law X law_ax31_2 := by
  simp only [Law, law_ax31_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (0 : Fin 3) 1 A x

theorem ax31_3_valid : Law X law_ax31_3 := by
  simp only [Law, law_ax31_3, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (0 : Fin 3) 2 A x

theorem ax32_1_valid : Law X law_ax32_1 := by
  simp only [Law, law_ax32_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (1 : Fin 3) 0 A x

theorem ax32_2_valid : Law X law_ax32_2 := by
  simp only [Law, law_ax32_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (1 : Fin 3) 1 A x

theorem ax32_3_valid : Law X law_ax32_3 := by
  simp only [Law, law_ax32_3, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (1 : Fin 3) 2 A x

theorem ax33_1_valid : Law X law_ax33_1 := by
  simp only [Law, law_ax33_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (2 : Fin 3) 0 A x

theorem ax33_2_valid : Law X law_ax33_2 := by
  simp only [Law, law_ax33_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (2 : Fin 3) 1 A x

theorem ax33_3_valid : Law X law_ax33_3 := by
  simp only [Law, law_ax33_3, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  exact along_axis (2 : Fin 3) 2 A x

theorem back_1_valid : Law X law_back_1 := by
  simp only [Law, law_back_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem back_2_valid : Law X law_back_2 := by
  simp only [Law, law_back_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem back_3_valid : Law X law_back_3 := by
  simp only [Law, law_back_3, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem both_1_valid : Law X law_both_1 := by
  simp only [Law, law_both_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem both_2_valid : Law X law_both_2 := by
  simp only [Law, law_both_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem diag2_1_valid : Law X law_diag2_1 := by
  simp only [Law, law_diag2_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem diag2_2_valid : Law X law_diag2_2 := by
  simp only [Law, law_diag2_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem diag3_1_valid : Law X law_diag3_1 := by
  simp only [Law, law_diag3_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem diag3_2_valid : Law X law_diag3_2 := by
  simp only [Law, law_diag3_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem diag3_3_valid : Law X law_diag3_3 := by
  simp only [Law, law_diag3_3, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem flip_1_valid : Law X law_flip_1 := by
  simp only [Law, law_flip_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem flip_2_valid : Law X law_flip_2 := by
  simp only [Law, law_flip_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem front_1_valid : Law X law_front_1 := by
  simp only [Law, law_front_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem front_2_valid : Law X law_front_2 := by
  simp only [Law, law_front_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem front_3_valid : Law X law_front_3 := by
  simp only [Law, law_front_3, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem inc_lin_valid : Law X law_inc_lin := by
  simp only [Law, law_inc_lin, eval, interpBind, hold_every, interpBinary, hold_equal]
  rfl

theorem inc_origin_valid : Law X law_inc_origin := by
  exact (hold_equal _ _).mpr rfl

theorem inc_scale_valid : Law X law_inc_scale := by
  simp only [Law, law_inc_scale, eval, interpBind, hold_every, interpBinary, hold_equal]
  rfl

theorem repeatL_1_valid : Law X law_repeatL_1 := by
  simp only [Law, law_repeatL_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem repeatL_2_valid : Law X law_repeatL_2 := by
  simp only [Law, law_repeatL_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem repeatL_3_valid : Law X law_repeatL_3 := by
  simp only [Law, law_repeatL_3, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem repeatR_1_valid : Law X law_repeatR_1 := by
  simp only [Law, law_repeatR_1, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem repeatR_2_valid : Law X law_repeatR_2 := by
  simp only [Law, law_repeatR_2, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

theorem repeatR_3_valid : Law X law_repeatR_3 := by
  simp only [Law, law_repeatR_3, eval, interpBind, hold_every, interpBinary, hold_equal]
  exact inc_mono _ _ rfl

end
end ToposProof.Gravity.Tangent
