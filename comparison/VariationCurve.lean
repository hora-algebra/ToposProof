import comparison.VariationLinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The linearized Einstein operator is the derivative of the Einstein
operator along curves of metrics. For a jointly smooth curve g_t of metrics
on coordinate space, the ordinary t-derivative of the Einstein expression
of g_t is the explicit linearized expression evaluated on h = ∂g/∂t. The
statement uses only real functions, their Fréchet derivatives and the
coordinate formulas. The proof sends a function f(t, x) to the dual number
f + ε ∂f/∂t at a fixed time. -/

namespace ToposProof.Gravity.Linear
open GR GR.Variation TrivSqZeroExt
open scoped DualNumber ContDiff

section Algebra
variable {A B C I : Type*} [CommRing A] [CommRing B] [CommRing C] [Fintype I]

/-- The left side of the linearized Einstein equation. -/
def einsteinVar (d : I → A → A) (g H h : I → I → A) (half Λ Λ' : A) (i j : I) : A :=
  ricciVar d g H h half i j + (Λ - half * trace H (ricciOf d g H half)) * h i j +
    (Λ' - half * scalarVar d g H h half) * g i j

theorem linearizedField_iff {d : I → A → A} {g H h S S' : I → I → A} {half Λ Λ' κ κ' : A} :
    LinearizedField d g H h half Λ Λ' κ κ' S S' ↔
      ∀ i j, einsteinVar d g H h half Λ Λ' i j = κ * S' i j + κ' * S i j := Iff.rfl

variable {δ : I → B → B} {d : I → C → C}

/-- The Einstein expression is natural for ring maps commuting with the
partial derivatives. -/
theorem map_einstein (f : B →+* C) (c : ∀ i x, f (δ i x) = d i (f x))
    (g H : I → I → B) (half Λ : B) (i j : I) :
    f (einstein g H (ricciOf δ g H half) half Λ i j) =
      einstein (fun i j => f (g i j)) (fun i j => f (H i j))
        (ricciOf d (fun i j => f (g i j)) (fun i j => f (H i j)) (f half)) (f half) (f Λ) i j := by
  simp only [einstein, ricciOf, ricci, curvature, christoffel, trace, map_add, map_sub, map_mul,
    map_sum, c]

/-- Restriction together with one derivative, as a map to dual numbers. -/
def jet {δ : I → B → B} {D : B → B} (v : Variation δ D) (r : B →+* A) : B →+* A[ε] where
  toFun x := dual (r x) (r (D x))
  map_zero' := TrivSqZeroExt.ext (map_zero r) (by
    change r (D 0) = 0
    rw [show D 0 = 0 from map_zero v.additive, map_zero])
  map_one' := TrivSqZeroExt.ext (map_one r) (by
    have e := v.mul 1 1
    rw [mul_one, one_mul, mul_one, left_eq_add] at e
    change r (D 1) = 0
    rw [e, map_zero])
  map_add' x y := TrivSqZeroExt.ext (map_add r x y) (by
    change r (D (x + y)) = r (D x) + r (D y)
    rw [v.add, map_add])
  map_mul' x y := TrivSqZeroExt.ext (map_mul r x y) (by
    change r (D (x * y)) = r x * r (D y) + r (D x) * r y
    rw [v.mul, map_add, map_mul, map_mul, add_comm])

omit [Fintype I] in
theorem variation_half {D : B → B} (v : Variation δ D) {q : B} (two : q + q = 1) : D q = 0 :=
  Partial.half (d := fun _ : Unit => D) ⟨fun _ => v.add, fun _ => v.mul, fun _ _ _ => rfl⟩ two ()

variable [DecidableEq I] {d : I → A → A}

/-- Differentiating the Einstein expression by any commuting derivation and
then restricting gives the linearized expression. -/
theorem derivative_einstein {D : B → B} (v : Variation δ D) (r : B →+* A)
    (c : ∀ i x, r (δ i x) = d i (r x)) {g H : I → I → B} (m : Metric g H)
    {half : B} (two : half + half = 1) (Λ : B) (i j : I) :
    r (D (einstein g H (ricciOf δ g H half) half Λ i j)) =
      einsteinVar d (fun i j => r (g i j)) (fun i j => r (H i j)) (fun i j => r (D (g i j)))
        (r half) (r Λ) (r (D Λ)) i j := by
  have cj (i : I) (x : B) : jet v r (δ i x) = prolong d i (jet v r x) :=
    TrivSqZeroExt.ext (c i x) ((congrArg r (v.comm i x)).trans (c i (D x)))
  have mj : Metric (fun i j => dual (r (g i j)) (r (D (g i j)))) (fun i j => jet v r (H i j)) := by
    refine ⟨fun i j => congrArg (jet v r) (m.symm i j),
      fun i j => congrArg (jet v r) (m.invSymm i j), fun i j => ?_⟩
    have e := congrArg (jet v r) (m.inv i j)
    rw [map_sum] at e
    simp only [map_mul, apply_ite (jet v r), map_one, map_zero] at e
    exact e
  have hj : jet v r half = inl (r half) :=
    TrivSqZeroExt.ext rfl (by
      change r (D half) = 0
      rw [variation_half v two, map_zero])
  have e := map_einstein (jet v r) cj g H half Λ i j
  rw [hj] at e
  have K : (fun i j => jet v r (H i j)) = fun i j => dual (r (H i j))
      (inverseVar (fun i j => r (H i j)) (fun i j => r (D (g i j))) i j) := (metric_dual mj).2.2
  rw [K] at e
  exact congrArg TrivSqZeroExt.snd (e.trans (einstein_pair (r Λ) (r (D Λ)) i j))

end Algebra

section Smooth
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ring of smooth real functions on a normed space. -/
def smoothRing : Subring (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := show ContDiff ℝ ∞ (fun _ : E => (0 : ℝ)) from contDiff_const
  one_mem' := show ContDiff ℝ ∞ (fun _ : E => (1 : ℝ)) from contDiff_const
  add_mem' {f g} a b := (show ContDiff ℝ ∞ f from a).add (show ContDiff ℝ ∞ g from b)
  mul_mem' {f g} a b := (show ContDiff ℝ ∞ f from a).mul (show ContDiff ℝ ∞ g from b)
  neg_mem' {f} a := (show ContDiff ℝ ∞ f from a).neg

variable {E}

theorem smooth_differentiable (f : smoothRing E) : Differentiable ℝ f.1 :=
  (show ContDiff ℝ ∞ f.1 from f.2).differentiable (by simp)

/-- The derivative of a smooth function in a fixed direction. -/
noncomputable def along (v : E) (f : smoothRing E) : smoothRing E :=
  ⟨fun x => fderiv ℝ f.1 x v,
    ((contDiff_infty_iff_fderiv.mp (show ContDiff ℝ ∞ f.1 from f.2)).2).clm_apply contDiff_const⟩

theorem along_add (v : E) (f g : smoothRing E) : along v (f + g) = along v f + along v g := by
  refine Subtype.ext (funext fun x => ?_)
  change fderiv ℝ (f.1 + g.1) x v = _
  rw [fderiv_add (smooth_differentiable f x) (smooth_differentiable g x)]
  rfl

theorem along_mul (v : E) (f g : smoothRing E) :
    along v (f * g) = along v f * g + f * along v g := by
  refine Subtype.ext (funext fun x => ?_)
  change fderiv ℝ (f.1 * g.1) x v = fderiv ℝ f.1 x v * g.1 x + f.1 x * fderiv ℝ g.1 x v
  rw [fderiv_mul (smooth_differentiable f x) (smooth_differentiable g x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem along_along (v w : E) (f : smoothRing E) (x : E) :
    (along v (along w f)).1 x = fderiv ℝ (fderiv ℝ f.1) x v w := by
  have H := (contDiff_infty_iff_fderiv.mp (show ContDiff ℝ ∞ f.1 from f.2)).2.differentiable
    (by simp) x
  change fderiv ℝ (fun y => fderiv ℝ f.1 y w) x v = _
  rw [fderiv_clm_apply H (differentiableAt_const w)]
  simp

theorem along_comm (v w : E) (f : smoothRing E) :
    along v (along w f) = along w (along v f) := by
  refine Subtype.ext (funext fun x => ?_)
  rw [along_along, along_along]
  exact ((show ContDiff ℝ ∞ f.1 from f.2).contDiffAt).isSymmSndFDerivAt (by simp) v w

end Smooth

section Curve
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The partial derivatives of a real function on coordinate space. -/
noncomputable def partialD (i : I) (f : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Restriction of a function of time and position to one time. -/
def atTime (t : ℝ) : smoothRing (ℝ × (I → ℝ)) →+* ((I → ℝ) → ℝ) where
  toFun f x := f.1 (t, x)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem atTime_partial (t : ℝ) (i : I) (f : smoothRing (ℝ × (I → ℝ))) :
    atTime t (along (0, Pi.single i 1) f) = partialD i (atTime t f) := by
  funext x
  have e := (smooth_differentiable f (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)
  change _ = fderiv ℝ (f.1 ∘ fun x => (t, x)) x (Pi.single i 1)
  rw [e.fderiv]
  rfl

omit [DecidableEq I] in
theorem atTime_hasDerivAt (t : ℝ) (f : smoothRing (ℝ × (I → ℝ))) (x : I → ℝ) :
    HasDerivAt (fun s => f.1 (s, x)) (atTime t (along (1, 0) f) x) t :=
  (smooth_differentiable f (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem time_variation :
    Variation (fun i : I => along ((0, Pi.single i 1) : ℝ × (I → ℝ))) (along (1, 0)) :=
  ⟨along_add _, along_mul _, fun _ => along_comm _ _⟩

private theorem smooth_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → Matrix I I ℝ) (s : ∀ i j, ContDiff ℝ ∞ (fun p => M p i j)) :
    ContDiff ℝ ∞ (fun p => (M p).det) := by
  simp only [Matrix.det_apply, zsmul_eq_mul, Units.smul_def]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => s _ _)

/-- The inverse of a jointly smooth curve of metrics is jointly smooth. -/
theorem smooth_inverse {g H : ℝ → I → I → (I → ℝ) → ℝ}
    (sg : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × (I → ℝ) => g p.1 i j p.2))
    (m : ∀ t, Metric (g t) (H t)) (i j : I) :
    ContDiff ℝ ∞ (fun p : ℝ × (I → ℝ) => H p.1 i j p.2) := by
  let M (p : ℝ × (I → ℝ)) : Matrix I I ℝ := Matrix.of fun i j => g p.1 i j p.2
  let N (p : ℝ × (I → ℝ)) : Matrix I I ℝ := Matrix.of fun i j => H p.1 i j p.2
  have inv (p) : M p * N p = 1 := by
    ext a b
    have e := congrFun ((m p.1).inv a b) p.2
    rw [Finset.sum_apply] at e
    refine e.trans ?_
    rw [Matrix.one_apply]
    split <;> rfl
  have unit (p) : (M p).det ≠ 0 := (Matrix.isUnit_det_of_right_inverse (inv p)).ne_zero
  have form (p) : N p i j = ((M p).det)⁻¹ * (M p).adjugate i j := by
    rw [← Matrix.inv_eq_right_inv (inv p), Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  change ContDiff ℝ ∞ (fun p => N p i j)
  simp only [form, Matrix.adjugate_apply]
  refine ((smooth_det M sg).inv unit).mul (smooth_det _ fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split
  · exact contDiff_const
  · exact sg a b

/-- Along a jointly smooth curve of metrics g_t, the derivative in t of the
Einstein expression is the linearized Einstein expression at g_t, with
perturbation ∂g/∂t and varying cosmological function. -/
theorem einstein_hasDerivAt (g H : ℝ → I → I → (I → ℝ) → ℝ) (Λ : ℝ → (I → ℝ) → ℝ)
    (sg : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × (I → ℝ) => g p.1 i j p.2))
    (sL : ContDiff ℝ ∞ (fun p : ℝ × (I → ℝ) => Λ p.1 p.2))
    (m : ∀ t, Metric (g t) (H t)) (t : ℝ) (i j : I) (x : I → ℝ) :
    HasDerivAt
      (fun s => einstein (g s) (H s) (ricciOf partialD (g s) (H s) (fun _ => 1/2))
        (fun _ => 1/2) (Λ s) i j x)
      (einsteinVar partialD (g t) (H t) (fun i j x => deriv (fun s => g s i j x) t)
        (fun _ => 1/2) (Λ t) (fun x => deriv (fun s => Λ s x) t) i j x) t := by
  let G : I → I → smoothRing (ℝ × (I → ℝ)) := fun i j => ⟨_, sg i j⟩
  let K : I → I → smoothRing (ℝ × (I → ℝ)) := fun i j => ⟨_, smooth_inverse sg m i j⟩
  let L : smoothRing (ℝ × (I → ℝ)) := ⟨_, sL⟩
  let q : smoothRing (ℝ × (I → ℝ)) := ⟨fun _ => 1/2,
    show ContDiff ℝ ∞ (fun _ : ℝ × (I → ℝ) => (1/2 : ℝ)) from contDiff_const⟩
  have two : q + q = 1 := Subtype.ext (funext fun _ => add_halves (1 : ℝ))
  have M : Metric G K := by
    refine ⟨fun i j => Subtype.ext (funext fun p => congrFun ((m p.1).symm i j) p.2),
      fun i j => Subtype.ext (funext fun p => congrFun ((m p.1).invSymm i j) p.2),
      fun i j => Subtype.ext (funext fun p => ?_)⟩
    have e := congrFun ((m p.1).inv i j) p.2
    have l : (∑ k, G i k * K k j).1 p = (∑ k, g p.1 i k * H p.1 k j) p.2 := by
      change atTime p.1 (∑ k, G i k * K k j) p.2 = _
      rw [map_sum]
      rfl
    rw [l, e]
    split <;> rfl
  have rate (f : smoothRing (ℝ × (I → ℝ))) :
      atTime t (along (1, 0) f) = fun x => deriv (fun s => f.1 (s, x)) t :=
    funext fun x => (atTime_hasDerivAt t f x).deriv.symm
  have e := atTime_hasDerivAt t
    (einstein G K (ricciOf (fun i => along (0, Pi.single i 1)) G K q) q L i j) x
  have lin := derivative_einstein time_variation (atTime t) (atTime_partial t) M two L i j
  simp only [rate] at lin
  rw [rate, lin] at e
  have curve (s : ℝ) := congrFun (map_einstein (atTime s) (atTime_partial s) G K q L i j) x
  exact e.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (curve s).symm)

/-- A smooth curve of solutions has a tangent that solves the linearized
equation. -/
theorem tangent_solves (g H S : ℝ → I → I → (I → ℝ) → ℝ) (Λ κ : ℝ → (I → ℝ) → ℝ)
    (sg : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × (I → ℝ) => g p.1 i j p.2))
    (sS : ∀ i j x, Differentiable ℝ (fun t => S t i j x))
    (sL : ContDiff ℝ ∞ (fun p : ℝ × (I → ℝ) => Λ p.1 p.2))
    (sk : ∀ x, Differentiable ℝ (fun t => κ t x))
    (m : ∀ t, Metric (g t) (H t))
    (e : ∀ t, GR.Field (g t) (H t) (ricciOf partialD (g t) (H t) (fun _ => 1/2)) (S t)
      (fun _ => 1/2) (Λ t) (κ t)) (t : ℝ) :
    LinearizedField partialD (g t) (H t) (fun i j x => deriv (fun s => g s i j x) t)
      (fun _ => 1/2) (Λ t) (fun x => deriv (fun s => Λ s x) t)
      (κ t) (fun x => deriv (fun s => κ s x) t)
      (S t) (fun i j x => deriv (fun s => S s i j x) t) := by
  refine linearizedField_iff.mpr fun i j => funext fun x => ?_
  have a := einstein_hasDerivAt g H Λ sg sL m t i j x
  simp only [fun s => congrFun (e s i j) x] at a
  have b := (sk x t).hasDerivAt.mul (sS i j x t).hasDerivAt
  refine (a.unique b).trans ?_
  change _ = κ t x * deriv (fun s => S s i j x) t + deriv (fun s => κ s x) t * S t i j x
  ring

end Curve

end ToposProof.Gravity.Linear

#print axioms ToposProof.Gravity.Linear.derivative_einstein
#print axioms ToposProof.Gravity.Linear.einstein_hasDerivAt
#print axioms ToposProof.Gravity.Linear.tangent_solves
