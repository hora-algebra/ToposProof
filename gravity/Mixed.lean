import gravity.Scalar
import GR.LocalInfinitesimal

/-! An actual sheaf stage where stagewise universal quantification gives
the wrong answer. The ordinary parameter space is a singleton. -/
namespace ToposProof.Gravity.Mixed
open GR.Synthetic GR.Synthetic.Formal GR.Smooth
noncomputable section

abbrev U : Domain Empty := ⟨Set.univ, isOpen_univ⟩
abbrev point : Point U := ⟨fun _ => 0, Set.mem_univ _⟩
abbrev T : Test := ⟨Empty,U,[]⟩
abbrev first := T.tangent
abbrev second := first.tangent
abbrev slot : dual.Slot := ()

def baseRing : T.alg.ring ≃+* ℝ where
  toFun := GR.Smooth.eval point
  invFun := C U
  left_inv f := GR.Smooth.ext fun x => by
    have e : x = point := Subtype.ext (funext fun i => nomatch i)
    rw [e]
    rfl
  right_inv _ := rfl
  map_add' := map_add _
  map_mul' := map_mul _

theorem reduced (x : T.alg.ring) (h : x*x = 0) : x = 0 := by
  apply baseRing.injective
  rw [map_zero]
  exact mul_self_eq_zero.mp (by rw [← map_mul, h, map_zero])

abbrev eps := infinitesimalGenerator T
abbrev eta := infinitesimalGenerator first
abbrev up : Arrow first.alg second.alg := dual.includeConst first.alg

theorem single_stage (d : Delta.obj first.alg) :
    inc.app d * inc.app eps = 0 := by
  apply (exactRing first).symm.injective
  rw [map_mul, map_zero]
  let x := (exactRing first).symm (inc.app d)
  have hx : x * x = 0 := by
    unfold x
    rw [← map_mul, square, map_zero]
  have hz : (dual.base T.alg).hom x = 0 :=
    reduced _ (by erw [← map_mul, hx, map_zero])
  exact dual.mixed_zero hz (dual.base_param T.alg slot)

theorem mixed_slope :
    dual.slope first.alg ((exactRing second).symm
      (inc.app eta * R.map up (inc.app eps))) slot = dual.parameter T.alg slot := by
  rw [map_mul]
  change dual.slope first.alg
    (dual.parameter first.alg slot *
      (dual.includeConst first.alg).hom (dual.parameter T.alg slot)) slot = _
  erw [dual.slope_mul, dual.base_param, zero_mul, zero_add, dual.base_const, dual.slope_param]
  simp [GR.axis]
  exact one_mul (show first.alg.ring from dual.parameter T.alg slot)

theorem mixed_ne : inc.app eta * R.map up (inc.app eps) ≠ 0 := by
  intro h
  have e := mixed_slope
  erw [h, map_zero, dual.slope_zero] at e
  exact generator_nonzero T point ((congrArg (constants first.alg) e.symm).trans (map_zero _))

#print axioms single_stage
#print axioms mixed_ne
end
end ToposProof.Gravity.Mixed
