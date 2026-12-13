import comparison.Dilation

/-! Ordinary points of the first-order disk and the first Taylor coefficient.
Evaluating at the generator is essential even for spacetime-constant fields. -/
namespace ToposProof.Gravity.Dilation
open GR.Synthetic GR.Synthetic.Formal Base Model Four Koszul Coordinates Mixed
noncomputable section

def origin (X : Sheaf) : Hom X delta :=
  factorD (zero.comp (E.bang X)) (fun _ _ => mul_zero 0)

theorem zero_at {X : Sheaf} {A : Stage} (x : X.space.obj A) :
    inc.app ((origin X).app x) = 0 := rfl

theorem ordinary (d : Hom terminal delta) : d = origin terminal := by
  have e : inc.app (d.app (A := T.alg) PUnit.unit) = 0 := by
    apply (exactRing T).symm.injective
    rw [map_zero]
    apply reduced
    rw [← map_mul, square, map_zero]
  apply Morph.ext
  intro A x
  apply inc_injective
  rw [zero_at]
  let φ : Arrow T.alg A :=
    classify (U := Mixed.U) (S := A) (x := fun i => nomatch i) (fun _ _ => Set.mem_univ _)
  have h := (inc.comp d).natural φ PUnit.unit
  change subst φ (inc.app (d.app PUnit.unit)) = inc.app (d.app x) at h
  rw [e, map_zero] at h
  exact h.symm

theorem reduced_point {A : Stage} (free : ∀ a : A.ring, a*a = 0 → a = 0)
    (test : Test) (φ : Arrow test.alg A) (d : Delta.obj test.alg) :
    φ.hom ((exactRing test).symm (inc.app d)) = 0 := by
  apply free
  rw [← map_mul, ← map_mul, square, map_zero, map_zero]

def firstCoeff (a : Hom delta line) : ℝ :=
  baseRing (dual.slope T.alg ((exactRing first).symm (a.app eps)) slot)

theorem slope (a b : Hom delta line) (h : ∀ A (d : Delta.obj A),
    a.app d = 1 + inc.app d ∧ b.app d = 1) :
    firstCoeff a = 1 ∧ firstCoeff b = 0 := by
  obtain ⟨ha, hb⟩ := h _ eps
  unfold firstCoeff
  rw [ha, hb, map_add, map_one]
  erw [dual.slope_add, dual.slope_one, zero_add]
  change baseRing (dual.slope T.alg (dual.parameter T.alg slot) slot) = 1 ∧ _
  rw [dual.slope_param]
  simp [GR.axis]

#print axioms ordinary
#print axioms slope
end
end ToposProof.Gravity.Dilation
