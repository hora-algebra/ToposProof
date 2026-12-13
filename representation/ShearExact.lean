import representation.ShearExistence
import Mathlib.Algebra.Exact.Basic
import Mathlib.RepresentationTheory.Intertwining

/-! The nonsplit extension of the trivial complex representation by itself. -/
namespace ToposProof.Representations.Shear
noncomputable section

abbrev trivial := Representation.trivial ℂ G ℂ

def inclusion : trivial.IntertwiningMap representation where
  toLinearMap := LinearMap.inl ℂ ℂ ℂ
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    change (x, (0 : ℂ)) = T g.toAdd (x,0)
    simp

def quotient : representation.IntertwiningMap trivial where
  toLinearMap := LinearMap.snd ℂ ℂ ℂ
  isIntertwining' _ := rfl

theorem exact_sequence :
    Function.Injective inclusion ∧ Function.Exact inclusion quotient ∧
      Function.Surjective quotient := by
  refine ⟨fun _ _ h => congrArg Prod.fst h, ?_, fun y => ⟨(0, y), rfl⟩⟩
  intro v
  constructor
  · intro h
    exact ⟨v.1, Prod.ext rfl h.symm⟩
  · rintro ⟨x, rfl⟩
    rfl

-- A chosen section and retraction after forgetting the action.
def liftZero : ℂ →ₗ[ℂ] Plane := LinearMap.inr ℂ ℂ ℂ
def dropSecond : Plane →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ ℂ

theorem underlying :
    Function.RightInverse liftZero quotient ∧
    Function.LeftInverse dropSecond inclusion ∧ liftZero.range = chosen.val := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact (zero_mul y).symm
  · rintro ⟨x, y⟩ h
    change x = 0 * y at h
    rw [h, zero_mul]
    exact ⟨y, rfl⟩

theorem fixed_axis (v : Plane) : T 1 v = v ↔ v ∈ axis := by
  rcases v with ⟨x, y⟩
  simp

theorem no_section (s : trivial.IntertwiningMap representation)
    (h : Function.RightInverse s quotient) : False := by
  have fix : T 1 (s 1) = s 1 := (s.isIntertwining _ _ (Multiplicative.ofAdd (1 : ℤ)) 1).symm
  have hz : quotient (s 1) = 0 := (fixed_axis _).mp fix
  exact one_ne_zero ((h 1).symm.trans hz)

theorem no_retraction (r : representation.IntertwiningMap trivial)
    (h : Function.LeftInverse r inclusion) : False := by
  let y : Plane := (0,1)
  have fixed : r (T 1 y) = r y :=
    r.isIntertwining _ _ (Multiplicative.ofAdd (1 : ℤ)) y
  have step : T 1 y = inclusion 1 + y := by
    change T 1 (0,1) = ((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ))
    simp
  rw [step, map_add, h 1] at fixed
  exact one_ne_zero (add_right_cancel (fixed.trans (zero_add _).symm))

#print axioms exact_sequence
#print axioms underlying
#print axioms no_section
#print axioms no_retraction
end
end ToposProof.Representations.Shear
