import GR.SmoothMap
import GR.SyntheticChart
import GR.WaveFamily

/-! Comparison on the same functions, using the naturality of an observable
for the homomorphism of evaluation at a real point with a tangent vector. -/
noncomputable section
namespace GR.Smooth
open scoped ContDiff DualNumber
open TrivSqZeroExt

variable {I J : Type} [Fintype I] [Fintype J] {U : Domain I} {V : Domain J}

/-- First-order evaluation on a real chart, valued in real dual numbers. -/
def probe (x : Point U) (v : I → ℝ) : Fn U →+* ℝ[ε] where
  toFun f := (eval x f, fderiv ℝ (extFn f.val) x.val v)
  map_zero' := by
    refine TrivSqZeroExt.ext rfl ?_
    change fderiv ℝ (extFn (0 : Fn U).val) x.val v = 0
    rw [derivative_ext _ (F:=fun _ => 0) (fun _ => rfl), fderiv_fun_const]
    rfl
  map_one' := by
    refine TrivSqZeroExt.ext rfl ?_
    change fderiv ℝ (extFn (1 : Fn U).val) x.val v = 0
    rw [derivative_ext _ (F:=fun _ => 1) (fun _ => rfl), fderiv_fun_const]
    rfl
  map_add' f g := by
    refine TrivSqZeroExt.ext rfl ?_
    change fderiv ℝ (extFn (f+g).val) x.val v = _
    rw [derivative_ext (f+g) (F:=extFn f.val + extFn g.val)
      (fun y => by simp only [Pi.add_apply, ext_val]; rfl), fderiv_add (diff f x) (diff g x)]
    rfl
  map_mul' f g := by
    refine TrivSqZeroExt.ext rfl ?_
    change fderiv ℝ (extFn (f*g).val) x.val v =
      eval x f * fderiv ℝ (extFn g.val) x.val v + fderiv ℝ (extFn f.val) x.val v * eval x g
    rw [derivative_ext (f*g) (F:=extFn f.val * extFn g.val)
      (fun y => by simp only [Pi.mul_apply, ext_val]; rfl), fderiv_mul (diff f x) (diff g x)]
    simp only [add_apply, smul_apply, smul_eq_mul, ext_val]
    rw [mul_comm _ (eval x g)]
    rfl

theorem probe_C (x : Point U) (v : I → ℝ) (r : ℝ) :
    probe x v (C U r) = inl r := by
  refine TrivSqZeroExt.ext rfl ?_
  change fderiv ℝ (extFn (C U r).val) x.val v = 0
  rw [derivative_ext _ (F:=fun _ => r) (fun _ => rfl), fderiv_fun_const]
  rfl

theorem probe_coord (x : Point U) (v : I → ℝ) (i : I) :
    probe x v (coord U i) = (x.val i, v i) := by
  refine TrivSqZeroExt.ext rfl ?_
  change fderiv ℝ (extFn (coord U i).val) x.val v = v i
  rw [derivative_ext _ (F:=fun y => y i) (fun _ => rfl),
    (hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I => ℝ) i x.val).fderiv]
  rfl

theorem probe_injective :
    Function.Injective (fun p : Point U × (I → ℝ) => probe p.1 p.2) := by
  intro p q h
  have coordEq (i : I) := congrArg (fun z : Fn U →+* ℝ[ε] => z (coord U i)) h
  simp only [probe_coord] at coordEq
  exact Prod.ext (Subtype.ext <| funext fun i => congrArg fst (coordEq i))
    (funext fun i => congrArg snd (coordEq i))

theorem probe_pullback (F : Map U V) (x : Point U) (v : I → ℝ) (f : Fn V) :
    probe x v (F.pullback f) = probe (F.atPt x) (F.push x v) f := by
  refine TrivSqZeroExt.ext (F.pull_apply f x) ?_
  change fderiv ℝ (extFn (F.pullback f).val) x.val v = _
  rw [F.derivative]
  rfl

def stage (U : Domain I) : SDG.Stage ℝ := ⟨Fn U, C U⟩
abbrev realStage : SDG.Stage ℝ := ⟨ℝ, RingHom.id _⟩

/-- The same natural function can be evaluated on the coordinate functions. -/
def interpret (U : Domain I) : SDG.Obs ℝ I →+* Fn U :=
  SDG.ev (stage U) (coord U)

theorem interpret_point (F : SDG.Obs ℝ I) (x : Point U) :
    eval x (interpret U F) = F.val realStage x.val :=
  F.property (stage U) realStage (eval x) (fun _ => rfl) (coord U)

theorem interpret_probe (F : SDG.Obs ℝ I) (x : Point U) (v : I → ℝ) :
    probe x v (interpret U F) = F.val realStage.dual (fun i => (x.val i, v i)) := by
  have H := F.property (stage U) realStage.dual (probe x v) (probe_C x v) (coord U)
  exact H.trans (congrArg (F.val realStage.dual) <| funext (probe_coord x v))

variable [DecidableEq I]

theorem interpret_deriv (i : I) (F : SDG.Obs ℝ I) :
    d i (interpret U F) = interpret U (SDG.deriv i F) := by
  apply ext
  intro x
  rw [interpret_point]
  change (probe x (dir i) (interpret U F)).snd =
    (F.val realStage.dual (SDG.jet realStage i x.val)).snd
  rw [interpret_probe]
  have eq : (fun j => ((x.val j, dir i j) : ℝ[ε])) = SDG.jet realStage i x.val := by
    funext j
    simp [dir, Pi.single_apply, SDG.jet, eq_comm]
  rw [eq]

/-- Interpreting the algebraic metric and then computing curvature gives
the ordinary real chart interpretation of each algebraic curvature entry. -/
theorem interpret_curvature (g h : I → I → SDG.Obs ℝ I) (half : SDG.Obs ℝ I) (a b i j : I) :
    let f := interpret U
    curvature d (christoffel d (fun i j => f (g i j)) (fun i j => f (h i j)) (f half)) a b i j =
    f (curvature SDG.deriv (christoffel SDG.deriv g h half) a b i j) := by
  dsimp only
  simp only [curvature, christoffel, map_sum, map_mul, map_sub, map_add, ← interpret_deriv]

theorem interpret_field (U : Domain I) {g h t : I → I → SDG.Obs ℝ I}
    {half Λ κ : SDG.Obs ℝ I}
    (sol : Field g h (ricci (curvature SDG.deriv (christoffel SDG.deriv g h half))) t half Λ κ) :
    let f := interpret U
    let G := fun i j => f (g i j)
    let H := fun i j => f (h i j)
    Field G H (ricci (curvature d (christoffel d G H (f half))))
      (fun i j => f (t i j)) (f half) (f Λ) (f κ) := by
  intro f G H i j
  have hsol := congrArg f (sol i j)
  simp only [einstein, trace, ricci, map_add, map_sub, map_mul, map_sum] at hsol
  unfold G H f
  simp only [einstein, trace, ricci, interpret_curvature]
  exact hsol

end GR.Smooth
