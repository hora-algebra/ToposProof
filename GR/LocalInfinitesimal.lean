import GR.LocalRing

/-!
# Failure of excluded middle even after sheaf descent

Every open restriction of the generic infinitesimal above a specified
ordinary point has a nonzero linear coefficient and zero real value.
Consequently neither side of the local disjunction can hold there.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth

def generator (T : Test) : R.obj T.tangent.alg :=
  constants _ (dual.parameter T.alg (show dual.Slot from ()))

def infinitesimalGenerator (T : Test) : Delta.obj T.tangent.alg :=
  (infinitesimal _).symm ⟨generator T,by
    unfold generator
    erw [← map_mul,dual.mixed_zero (dual.base_param _ _) (dual.base_param _ _),map_zero]⟩

theorem generator_res (T : Test) {V : Domain T.dim} (i : V.carrier ⊆ T.dom.carrier) :
    R.map (T.tangent.res i) (generator T) = generator (T.sub V) := by
  refine ((sample Line).natural (T.tangent.res i) (dual.parameter T.alg (show dual.Slot from ()))).trans ?_
  exact congrArg (constants (T.sub V).tangent.alg) (dual.map_param (T.res i) (show dual.Slot from ()))

theorem generator_nonzero (T : Test) (p : Point T.dom) : generator T ≠ 0 := by
  intro h
  have e : dual.parameter T.alg (show dual.Slot from ()) = 0 := (exactRing T.tangent).injective
    (h.trans (map_zero (exactRing T.tangent)).symm)
  have k := dual.slope_param T.alg (show dual.Slot from ()) (show dual.Slot from ())
  rw [e,dual.slope_zero] at k
  have z : (0 : T.alg.ring) = 1 := k.trans (ite_eq_left rfl)
  exact zero_ne_one (α:=ℝ) (by simpa using congrArg (value T.shape p) z)

theorem generator_nonunit (T : Test) (p : Point T.dom) : ¬ IsUnit (generator T) := by
  intro h
  have u := (unit_test _).mp h T.tangent (Arrow.id _) p
  apply u
  change value T.shape p ((dual.base T.alg).hom (dual.parameter T.alg (show dual.Slot from ()))) = 0
  rw [dual.base_param,map_zero]

theorem undecided (T : Test) (p : Point T.dom) :
    ¬ (disj zeroP (negation zeroP)).test (forget.app (infinitesimalGenerator T)) := by
  intro h
  obtain ⟨V,i,m,u⟩ := h T.tangent (Arrow.id _) p
  change (generator T |> R.map (T.tangent.res i)) = 0 ∨
    (negation zeroP).test (R.map (T.tangent.res i) (generator T)) at u
  erw [generator_res T (V:=V) i,neg_zero_unit] at u
  exact u.elim (generator_nonzero (T.sub V) ⟨p.val,m⟩) (generator_nonunit (T.sub V) ⟨p.val,m⟩)

theorem excluded_middle_fails :
    ¬ ∀ A (d : Delta.obj A), (disj zeroP (negation zeroP)).test (forget.app d) := by
  let U : Domain Unit := ⟨Set.univ,isOpen_univ⟩
  let W : Test := ⟨Unit,U,[]⟩
  exact fun h => undecided W ⟨fun _ => 0,Set.mem_univ _⟩ (h _ _)

end GR.Synthetic.Formal
