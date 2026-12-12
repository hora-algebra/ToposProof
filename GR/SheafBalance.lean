import GR.SheafMetric

/-!
# Field balance on all sheaf plots

The two sides of the equation are morphisms out of pairs of internal
paths with a common value at zero. Equality includes plots requiring
several charts. Restriction to the generic paths in each chart suffices
for the reverse implication.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime Fan
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {I : Type} [Fintype I] [DecidableEq I]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def scale (a : FunctionOn X) (s : OnPaths X Bool) : OnPaths X Bool where
  app z := a.app z.base * s.app z
  natural φ _ := (map_mul (subst φ) _ _).trans (congrArg₂ (·*·) (a.natural φ _) (s.natural φ _))

def add (r g : OnPaths X Bool) : OnPaths X Bool where
  app z := r.app z + g.app z
  natural φ _ := (map_add (subst φ) _ _).trans (congrArg₂ (·+·) (r.natural φ _) (g.natural φ _))

def Balance (r g s : Pairing X) (a b : FunctionOn X) : Prop :=
  ∀ (A : Stage) (z : (based (complete X) Bool).obj A),
    r.val.app z + a.app z.base * g.val.app z = b.app z.base * s.val.app z

theorem balance_maps (r g s : Pairing X) (a b : FunctionOn X) :
    Balance r g s a b ↔ add r.val (scale a g.val) = scale b s.val :=
  ⟨fun h => Morph.ext h,fun h _ z => congrArg (fun f => f.app z) h⟩

theorem read_add (r g : OnPaths X Bool) (W : Test) (z : PathTuple X Bool W.alg) :
    coefficient (add r g) W z = coefficient r W z + coefficient g W z := rfl

theorem read_scale (a : FunctionOn X) (s : OnPaths X Bool) (W : Test) (z : PathTuple X Bool W.alg) :
    coefficient (scale a s) W z = scalarAt a W z.atPoint * coefficient s W z := rfl

theorem balance_tests (r g s : Bilinear X) (a b : Scalar X) :
    Balance (tensorOf r) (tensorOf g) (tensorOf s) (functionOf a) (functionOf b) ↔
      ∀ (W : Test) (z : PathTuple X Bool W.alg),
        r.val.val W.alg z + a.val W.alg z.atPoint * g.val.val W.alg z =
        b.val W.alg z.atPoint * s.val.val W.alg z := by
  rw [balance_maps]
  have eq (F G : OnPaths X Bool) : F = G ↔
      ∀ W z, coefficient F W z = coefficient G W z :=
    ⟨fun e _ _ => congrArg (fun t => coefficient t _ _) e,coefficient_ext⟩
  rw [eq]
  simp only [read_add,read_scale,tensorOf_read,scalar_read]

theorem balance_forward (r g s : Bilinear X) (a b : Scalar X) (h : Synthetic.Balance r g s a b) :
    Balance (tensorOf r) (tensorOf g) (tensorOf s) (functionOf a) (functionOf b) := by
  apply (balance_tests r g s a b).mpr
  intro W z
  have k := h W.alg z.atPoint (z.vec true) (z.vec false)
  have e : Tensor.two (z.vec true) (z.vec false) = z.vec := funext fun i => by cases i <;> rfl
  unfold Bilinear.value at k
  rw [e,PathTuple.of_vec] at k
  exact k

theorem balance_iff (r g s : Bilinear (glued I M)) (a b : Scalar (glued I M)) :
    Balance (tensorOf r) (tensorOf g) (tensorOf s) (functionOf a) (functionOf b) ↔
      Synthetic.Balance r g s a b := by
  refine ⟨?_,balance_forward _ _ _ _ _⟩
  intro h
  apply (Spacetime.balance_iff r g s a b).mpr
  intro p i j
  let U := Smooth.Manifold.patch I p
  let x : Here I p (chartStage U) := genericPoint U
  let F := localFrame x
  let v := F.basis.symm (axis i)
  let w := F.basis.symm (axis j)
  have e := (balance_tests r g s a b).mp h (basic U)
    (.of ((into I p).app x) (Tensor.two v w))
  have k : Bilinear.value r v w + a.val (chartStage U) ((into I p).app x) * Bilinear.value g v w =
      b.val (chartStage U) ((into I p).app x) * Bilinear.value s v w := e
  have axis_eq (t : Bilinear (glued I M)) : Bilinear.value t v w = atMatrix t x i j := by
    rw [local_gram]
    change PerfectPairing.gram _ (F.basis (F.basis.symm _)) (F.basis (F.basis.symm _)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, PerfectPairing.components]
  rw [axis_eq,axis_eq,axis_eq] at k
  apply (smoothEquiv U).symm.injective
  exact k

end GR.Synthetic.Formal
