import comparison.VariationSolutions
import comparison.VariationFlow

/-! First-order changes of coordinates over D. A smooth vector field ξ gives
the map (ε, x) ↦ (ε, x + ε ξ(x)) of D × ℝ⁴ over D, with differential 1 + ε ∂ξ.
It pulls g + ε h back to g + ε (h + 𝓛_ξ g) and it moves the prescribed fields
and the observer in the same way. Solutions go to solutions. The action is
recorded without passing to a quotient, so perturbations that differ by a
Lie derivative remain different elements of the solution object. -/
namespace ToposProof.Gravity.Relative.First
open GR.Synthetic GR.Synthetic.Formal GR.Smooth
open Base Model Four Coordinates Koszul Chart
open TrivSqZeroExt
open Families (Label Spacetime)
open scoped DualNumber ContDiff
noncomputable section
variable {Y : Sheaf} {A : Stage}

/-- The first-order flow x ↦ x + ε ξ(x), with the parameter fixed. -/
def flowMap (ξ : K → Smooth) : Hom (World delta) (World delta) :=
  step (E.ident (World delta)) (moving ξ 0) (E.fst delta V)

theorem flow_vertical (ξ : K → Smooth) :
    E.comp (flowMap ξ) (E.fst delta V) = E.fst delta V := rfl

/-- Functions pull back along the flow by f ↦ f + ε ξ(f). -/
theorem flow_value (ξ : K → Smooth) (z : Smooth[ε]) :
    (dual z).comp (flowMap ξ) = dual (Linear.flow diff_partial ξ z) := by
  apply Morph.ext
  intro A p
  have k := slopes.law (dual z) (E.ident (World delta)) (moving ξ 0) (E.fst delta V) p
  refine Eq.trans k ?_
  have r (i : K) : (Coordinates.read (moving ξ 0) i).app p = evalAt p (dual (couple (ξ i) 0)) :=
    congrArg (fun f : Hom (World delta) line => f.app p) (Coordinates.entry _ i)
  simp only [slopes_dual, r]
  change evalAt p (dual z) + evalAt p eps * ∑ i, evalAt p (dual (couple (ξ i) 0)) *
    evalAt p (dual (GR.Variation.prolong diff i z)) = evalAt p (dual _)
  rw [← dual_eps]
  simp only [← map_mul, ← map_sum, ← map_add]
  congr 2
  apply TrivSqZeroExt.ext
  · rw [fst_add, fst_mul, fst_inr, zero_mul, add_zero]
    rfl
  · rw [snd_add, DualNumber.snd_mul, fst_inr, snd_inr, zero_mul, zero_add, one_mul, fst_sum]
    rfl

/-- The k-th coordinate function on D × V. -/
def position (k : K) : Hom (World delta) line := dual (inl (place k))

theorem position_app (k : K) (p : (World delta).space.obj A) :
    (position k).app p = Labels.coords p.2 k := by
  rw [position, dual_app, fst_inl, snd_inl, map_zero, mul_zero, add_zero, read_toChart]

theorem point_ext {f g : Hom Y (World delta)} (h : one f = one g)
    (k : ∀ i, (position i).comp f = (position i).comp g) : f = g := by
  apply Morph.ext
  intro A y
  refine Prod.ext (congrArg (fun m : Hom Y delta => m.app y) h)
    (Labels.coords_ext (Y := line) fun i => ?_)
  rw [← position_app, ← position_app]
  exact congrArg (fun m : Hom Y line => m.app y) (k i)

theorem flow_position (ξ : K → Smooth) (k : K) :
    (position k).comp (flowMap ξ) = dual (couple (place k) (ξ k)) := by
  rw [position, flow_value]
  congr 1
  refine TrivSqZeroExt.ext rfl ?_
  change 0 + ∑ i, ξ i * diff i (place k) = ξ k
  simp [diff_place]

/-- The flow of -ξ is the inverse change of coordinates. -/
theorem flow_inverse (ξ : K → Smooth) :
    (flowMap ξ).comp (flowMap (-ξ)) = Morph.id (World delta).space := by
  refine point_ext rfl fun k => ?_
  change ((position k).comp (flowMap ξ)).comp (flowMap (-ξ)) = position k
  rw [flow_position, flow_value, position]
  congr 1
  refine TrivSqZeroExt.ext rfl ?_
  change ξ k + ∑ i, (-ξ) i * diff i (place k) = 0
  simp [diff_place]

/-- At the origin of the disk the change of coordinates is the identity. -/
theorem flow_origin (ξ : K → Smooth) : (flowMap ξ).comp zeroSection = zeroSection := by
  refine point_ext rfl fun k => ?_
  change ((position k).comp (flowMap ξ)).comp zeroSection = (position k).comp zeroSection
  rw [flow_position, position, dual_zero, dual_zero]
  rfl

/-- The differential 1 + ε ∂ξ of the flow, at a generalized point. -/
def differential (ξ : K → Smooth) (p : Hom Y (World delta)) (a : Hom Y V) : Hom Y V :=
  tabulate fun k => ∑ i, (dual (Linear.jacobian diff ξ k i)).comp p * Coordinates.read a i

theorem differential_at (ξ : K → Smooth) (p : Hom Y (World delta)) (a : Hom Y V) (k : K)
    (y : Y.space.obj A) : Lorentz.components (differential ξ p a) y k =
      ∑ i, evalAt (p.app y) (dual (Linear.jacobian diff ξ k i)) *
        Lorentz.components a y i := by
  unfold Lorentz.components differential
  rw [Coordinates.entry]
  change evalAt y (∑ i : K, (dual (Linear.jacobian diff ξ k i)).comp p *
    Coordinates.read a i) = _
  rw [map_sum]
  rfl

theorem position_step (k : K) (p : Hom Y (World delta)) (a : Hom Y V) (t : Hom Y delta)
    (y : Y.space.obj A) : (position k).app ((step p a t).app y) =
      (position k).app (p.app y) + inc.app (t.app y) * Lorentz.components a y k := by
  rw [position_app, position_app]
  exact Labels.coords_assemble (Y := line) _ k

theorem flow_slope (ξ : K → Smooth) (k i : K) :
    GR.Variation.prolong diff i (couple (place k) (ξ k)) = Linear.jacobian diff ξ k i := by
  refine TrivSqZeroExt.ext ?_ rfl
  change diff i (place k) = if k = i then 1 else 0
  simp only [diff_place, eq_comm]

theorem flowed_step (ξ : K → Smooth) (k : K) (p : Hom Y (World delta)) (a : Hom Y V)
    (t : Hom Y delta) (y : Y.space.obj A) :
    (dual (couple (place k) (ξ k))).app ((step p a t).app y) =
      (dual (couple (place k) (ξ k))).app (p.app y) +
        inc.app (t.app y) * Lorentz.components (differential ξ p a) y k := by
  rw [slopes.law (dual (couple (place k) (ξ k))) p a t y, differential_at]
  simp only [slopes_dual, flow_slope]
  refine congrArg (fun r => _ + _ * r) (Finset.sum_congr rfl fun i _ => ?_)
  exact mul_comm _ _

private theorem compare_steps {W : Sheaf} {F : Hom W W} {P G : Hom W line} (e : P.comp F = G)
    (s q s' : Hom Y W) (c : R.obj A) (y : Y.space.obj A)
    (h : G.app (s.app y) = G.app (q.app y) + c)
    (k : P.app (s'.app y) = P.app ((F.comp q).app y) + c) :
    (P.comp (F.comp s)).app y = (P.comp s').app y := by
  subst e
  exact h.trans k.symm

theorem flow_parameter (ξ : K → Smooth) (q : Hom Y (World delta)) :
    one ((flowMap ξ).comp q) = one q := rfl

/-- The flow carries a spacetime step with velocity a to the step whose
velocity is the image of a under the differential. -/
theorem flow_step (ξ : K → Smooth) (p : Hom Y (World delta)) (a : Hom Y V) (t : Hom Y delta) :
    (flowMap ξ).comp (step p a t) = step ((flowMap ξ).comp p) (differential ξ p a) t := by
  have same : one ((flowMap ξ).comp (step p a t)) =
      one (step ((flowMap ξ).comp p) (differential ξ p a) t) :=
    (flow_parameter ξ _).trans ((vertical p a t).trans
      ((flow_parameter ξ p).symm.trans (vertical _ _ _).symm))
  refine point_ext same fun k => Morph.ext fun A y => ?_
  exact compare_steps (flow_position ξ k) (step p a t) p _ _ y (flowed_step ξ k p a t y)
    (position_step k ((flowMap ξ).comp p) (differential ξ p a) t y)

private theorem regroup {R : Type*} [CommRing R] (J G : K → K → R) (a b : K → R) :
    ∑ k, ∑ l, (∑ i, J k i * a i) * (∑ j, J l j * b j) * G k l =
      ∑ i, ∑ j, a i * b j * ∑ k, ∑ l, J k i * J l j * G k l := by
  have left (k l : K) : (∑ i, J k i * a i) * (∑ j, J l j * b j) * G k l =
      ∑ i, ∑ j, J k i * a i * (J l j * b j) * G k l := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
  have right (i j : K) : a i * b j * ∑ k, ∑ l, J k i * J l j * G k l =
      ∑ k, ∑ l, J k i * a i * (J l j * b j) * G k l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [left, right]
  calc
    _ = ∑ k, ∑ i, ∑ l, ∑ j, J k i * a i * (J l j * b j) * G k l :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, J k i * a i * (J l j * b j) * G k l := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, J k i * a i * (J l j * b j) * G k l :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem form_at (g h : K → K → Smooth) (p : Hom Y (World delta)) (a b : Hom Y V)
    (y : Y.space.obj A) :
    (apply₂ ((Coordinates.form (varied g h)).comp p) a b).app y =
      ∑ i, ∑ j, Lorentz.components a y i * Lorentz.components b y j *
        evalAt (p.app y) (dual (couple (g i j) (h i j))) := by
  rw [Lorentz.form_pull, Lorentz.form_gram]
  unfold varied
  rw [show (tabulate fun i => tabulate fun j => dual (g i j, h i j)) =
    tableOf fun i j => dual (couple (g i j) (h i j)) from rfl, tableOf_along]
  rfl

/-- The coefficient of the pulled back metric is h + 𝓛_ξ g. This holds on all
generalized points and vectors. -/
theorem metric_flow (ξ : K → Smooth) (g h : K → K → Smooth) (p : Hom Y (World delta))
    (a b : Hom Y V) :
    apply₂ ((Coordinates.form (varied g h)).comp ((flowMap ξ).comp p))
      (differential ξ p a) (differential ξ p b) =
    apply₂ ((Coordinates.form
      (varied g fun i j => h i j + Linear.lie diff ξ g i j)).comp p) a b := by
  apply Morph.ext
  intro A y
  rw [form_at, form_at]
  have value (z : Smooth[ε]) : evalAt (((flowMap ξ).comp p).app y) (dual z) =
      evalAt (p.app y) (dual (Linear.flow diff_partial ξ z)) :=
    congrArg (fun f : Hom (World delta) line => f.app (p.app y)) (flow_value ξ z)
  have pulled (i j : K) := congrArg (fun G : K → K → Smooth[ε] => evalAt (p.app y) (dual (G i j)))
    (Linear.pull_flow diff_partial ξ g h)
  simp only [GR.pull, map_sum, map_mul] at pulled
  change ∀ i j, _ = evalAt (p.app y) (dual (couple (g i j) (h i j + Linear.lie diff ξ g i j)))
    at pulled
  simp only [value, differential_at, ← pulled]
  exact regroup (fun k i => evalAt (p.app y) (dual (Linear.jacobian diff ξ k i)))
    (fun k l => evalAt (p.app y) (dual (Linear.flow diff_partial ξ (couple (g k l) (h k l)))))
    (Lorentz.components a y) (Lorentz.components b y)

/-- The bracket [ξ, u] in coordinates. -/
def bracket {A : Type*} [CommRing A] (d : K → A → A) (ξ u : K → A) (i : K) : A :=
  ∑ k, (ξ k * d k (u i) - u k * d k (ξ i))

/-- The moved observer u + ε (w + [ξ, u]) corresponds to u + ε w under the
differential of the flow. -/
theorem observer_flow (ξ u w : K → Smooth) (p : Hom Y (World delta)) :
    differential ξ p ((moving u fun i => w i + bracket diff ξ u i).comp p) =
      (moving u w).comp ((flowMap ξ).comp p) := by
  apply Coordinates.ext
  intro k
  apply Morph.ext
  intro A y
  have r (u w : K → Smooth) (i : K) (q : (World delta).space.obj A) :
      (Coordinates.read (moving u w) i).app q = evalAt q (dual (couple (u i) (w i))) :=
    congrArg (fun f : Hom (World delta) line => f.app q) (Coordinates.entry _ i)
  refine (differential_at ξ p _ k y).trans ?_
  change ∑ i, _ * (Coordinates.read (moving u _) i).app (p.app y) =
    (Coordinates.read (moving u w) k).app ((flowMap ξ).app (p.app y))
  simp only [r]
  refine Eq.trans ?_ (congrArg (fun f : Hom (World delta) line => f.app (p.app y))
    (flow_value ξ (couple (u k) (w k)))).symm
  change _ = evalAt (p.app y) (dual _)
  simp only [← map_mul, ← map_sum]
  congr 2
  apply TrivSqZeroExt.ext
  · rw [fst_sum]
    change ∑ i, (if k = i then (1 : Smooth) else 0) * u i = u k
    simp
  · rw [snd_sum]
    change ∑ i, ((if k = i then (1 : Smooth) else 0) * (w i + bracket diff ξ u i) +
      diff i (ξ k) * u i) = w k + ∑ i, ξ i * diff i (u k)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, bracket, Finset.sum_sub_distrib]
    rw [show ∑ i, diff i (ξ k) * u i = ∑ i, u i * diff i (ξ k) from
      Finset.sum_congr rfl fun i _ => mul_comm _ _]
    ring

section coefficients

theorem plain_symm (f : SmoothFunction) : plain (plainEquiv.symm f) = f.val :=
  plain_of f.val f.property

theorem plain_lieScalar (ξ : K → Smooth) (f : Smooth) :
    plain (Linear.lieScalar diff ξ f) =
      Linear.lieScalar Families.partialD (fun i => plain (ξ i)) (plain f) := by
  simp only [Linear.lieScalar, map_sum, map_mul, plain_diff]

theorem plain_lie (ξ : K → Smooth) (g : K → K → Smooth) (i j : K) :
    plain (Linear.lie diff ξ g i j) =
      Linear.lie Families.partialD (fun i => plain (ξ i)) (fun i j => plain (g i j)) i j := by
  simp only [Linear.lie, map_sum, map_add, map_mul, plain_diff]

theorem plain_bracket (ξ u : K → Smooth) (i : K) :
    plain (bracket diff ξ u i) =
      bracket Families.partialD (fun i => plain (ξ i)) (fun i => plain (u i)) i := by
  simp only [bracket, map_sum, map_sub, map_mul, plain_diff]

variable (ξ : Label → SmoothFunction)

/-- f' + ξ(f), again a smooth function. -/
def shiftScalar (f f' : SmoothFunction) : SmoothFunction :=
  ⟨f'.val + Linear.lieScalar Families.partialD (fun i => (ξ i).val) f.val, by
    have k := plain_smooth (plainEquiv.symm f' +
      Linear.lieScalar diff (fun i => plainEquiv.symm (ξ i)) (plainEquiv.symm f))
    simpa only [map_add, plain_lieScalar, plain_symm] using k⟩

/-- T' + 𝓛_ξ T for covariant two-tensors. -/
def shiftTensor (T T' : Label → Label → SmoothFunction) (i j : Label) : SmoothFunction :=
  ⟨(T' i j).val + Linear.lie Families.partialD (fun i => (ξ i).val) (fun i j => (T i j).val) i j,
    by
    have k := plain_smooth (plainEquiv.symm (T' i j) + Linear.lie diff
      (fun i => plainEquiv.symm (ξ i)) (fun i j => plainEquiv.symm (T i j)) i j)
    simpa only [map_add, plain_lie, plain_symm] using k⟩

/-- w + [ξ, u] for vector fields. -/
def shiftVector (u w : Label → SmoothFunction) (i : Label) : SmoothFunction :=
  ⟨(w i).val + bracket Families.partialD (fun i => (ξ i).val) (fun i => (u i).val) i, by
    have k := plain_smooth (plainEquiv.symm (w i) + bracket diff
      (fun i => plainEquiv.symm (ξ i)) (fun i => plainEquiv.symm (u i)) i)
    simpa only [map_add, plain_bracket, plain_symm] using k⟩

theorem shiftScalar_ring (f f' : SmoothFunction) : plainEquiv.symm (shiftScalar ξ f f') =
    plainEquiv.symm f' +
      Linear.lieScalar diff (fun i => plainEquiv.symm (ξ i)) (plainEquiv.symm f) := by
  apply plain_injective
  rw [plain_symm, map_add, plain_lieScalar]
  simp only [plain_symm]
  rfl

theorem shiftTensor_ring (T T' : Label → Label → SmoothFunction) (i j : Label) :
    plainEquiv.symm (shiftTensor ξ T T' i j) = plainEquiv.symm (T' i j) + Linear.lie diff
      (fun i => plainEquiv.symm (ξ i)) (fun i j => plainEquiv.symm (T i j)) i j := by
  apply plain_injective
  rw [plain_symm, map_add, plain_lie]
  simp only [plain_symm]
  rfl

theorem shiftVector_ring (u w : Label → SmoothFunction) (i : Label) :
    plainEquiv.symm (shiftVector ξ u w i) = plainEquiv.symm (w i) + bracket diff
      (fun i => plainEquiv.symm (ξ i)) (fun i => plainEquiv.symm (u i)) i := by
  apply plain_injective
  rw [plain_symm, map_add, plain_bracket]
  simp only [plain_symm]
  rfl

/-- The action of a first-order change of coordinates on the prescribed fields. -/
def Prescribed.moved (D : Prescribed) : Prescribed where
  Λ := D.Λ
  Λ' := shiftScalar ξ D.Λ D.Λ'
  κ := D.κ
  κ' := shiftScalar ξ D.κ D.κ'
  S := D.S
  S' := shiftTensor ξ D.S D.S'

/-- The action on a perturbation, h ↦ h + 𝓛_ξ g and w ↦ w + [ξ, u]. -/
def Perturbed.moved (q : Perturbed) : Perturbed where
  g := q.g
  h := shiftTensor ξ q.g q.h
  u := q.u
  w := shiftVector ξ q.u q.w

/-- The moved perturbation is the pullback of the metric on D × V along the
flow, tested on all generalized points and vectors. -/
theorem moved_metric (q : Perturbed) (p : Hom Y (World delta)) (a b : Hom Y V) :
    apply₂ ((Coordinates.form (matrix (q.moved ξ).over)).comp p) a b =
      let η := fun i => plainEquiv.symm (ξ i)
      apply₂ ((Coordinates.form (matrix q.over)).comp ((flowMap η).comp p))
        (differential η p a) (differential η p b) := by
  refine Eq.trans ?_ (metric_flow (fun i => plainEquiv.symm (ξ i))
    (fun i j => plainEquiv.symm (q.g i j)) (fun i j => plainEquiv.symm (q.h i j)) p a b).symm
  have e : matrix (q.moved ξ).over = varied (fun i j => plainEquiv.symm (q.g i j))
      (fun i j => plainEquiv.symm (q.h i j) + Linear.lie diff (fun i => plainEquiv.symm (ξ i))
        (fun i j => plainEquiv.symm (q.g i j)) i j) := by
    simp only [← shiftTensor_ring]
    rfl
  rw [e]

theorem moved_observer (q : Perturbed) (p : Hom Y (World delta)) :
    let η := fun i => plainEquiv.symm (ξ i)
    differential η p ((velocity (q.moved ξ).over).comp p) =
      (velocity q.over).comp ((flowMap η).comp p) := by
  refine Eq.trans ?_ (observer_flow (fun i => plainEquiv.symm (ξ i))
    (fun i => plainEquiv.symm (q.u i)) (fun i => plainEquiv.symm (q.w i)) p)
  have e : velocity (q.moved ξ).over = moving (fun i => plainEquiv.symm (q.u i))
      (fun i => plainEquiv.symm (q.w i) + bracket diff (fun i => plainEquiv.symm (ξ i))
        (fun i => plainEquiv.symm (q.u i)) i) := by
    simp only [← shiftVector_ring]
    rfl
  rw [e]

/-- Solutions of the linearized equation are preserved in both directions,
when the prescribed fields move with the metric. -/
theorem gauge (D : Prescribed) (q : Perturbed) :
    FirstVariation (D.moved ξ) (q.moved ξ) ↔ FirstVariation D q := by
  rw [← smooth_iff, ← smooth_iff]
  refine and_congr (exists_congr fun H => and_congr_right fun m => ?_) Iff.rfl
  have lie_symm (i j : K) : Linear.lie diff (fun i => plainEquiv.symm (ξ i))
      (fun i j => plainEquiv.symm (q.g i j)) i j = Linear.lie diff
        (fun i => plainEquiv.symm (ξ i)) (fun i j => plainEquiv.symm (q.g i j)) j i := by
    have s (a b : K) : plainEquiv.symm (q.g a b) = plainEquiv.symm (q.g b a) := m.symm a b
    unfold Linear.lie
    dsimp only
    refine congrArg₂ (· + ·) (by rw [s i j]) (Finset.sum_congr rfl fun a _ => ?_)
    rw [s a j, s i a]
    exact add_comm _ _
  refine and_congr ?_ (and_congr_right fun e => ?_)
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    change plainEquiv.symm (shiftTensor ξ q.g q.h i j) =
      plainEquiv.symm (shiftTensor ξ q.g q.h j i) ↔ _
    rw [shiftTensor_ring, shiftTensor_ring, lie_symm i j, add_left_inj]
  · refine Iff.trans (iff_of_eq ?_) (Linear.gauge_field diff_partial
      (fun i => plainEquiv.symm (ξ i)) m (GR.Synthetic.half_add _) e).symm
    simp only [← shiftTensor_ring, ← shiftScalar_ring]
    rfl

/-- The change of coordinates acts on relative solutions over D. -/
theorem gauge_solves (laws : Jet.Certified) (D : Prescribed) (q : Perturbed) :
    Solves (D.moved ξ).over (q.moved ξ).over ↔ Solves D.over q.over := by
  rw [first_variation laws, first_variation laws, gauge]

/-- In vacuum with Λ constant along ξ the prescribed data do not move, and
adding the Lie derivative of the metric preserves the solutions. -/
theorem gauge_vacuum (Λ : SmoothFunction)
    (flat : Linear.lieScalar Families.partialD (fun i => (ξ i).val) Λ.val = 0) (q : Perturbed) :
    FirstVariation (vacuumData Λ) (q.moved ξ) ↔ FirstVariation (vacuumData Λ) q := by
  have fixed : (vacuumData Λ).moved ξ = vacuumData Λ := by
    have z (i : Label) : Families.partialD i 0 = 0 := by
      funext v
      change fderiv ℝ (fun _ => (0 : ℝ)) v _ = 0
      simp
    have a : shiftScalar ξ Λ zeroFunction = zeroFunction :=
      Subtype.ext ((congrArg (0 + ·) flat).trans (add_zero _))
    have b : shiftScalar ξ zeroFunction zeroFunction = zeroFunction := by
      apply Subtype.ext
      change 0 + ∑ k, (ξ k).val * Families.partialD k 0 = 0
      simp [z]
    have c : shiftTensor ξ (fun _ _ => zeroFunction) (fun _ _ => zeroFunction) =
        fun _ _ => zeroFunction := by
      funext i j
      apply Subtype.ext
      change 0 + (∑ k, (ξ k).val * Families.partialD k 0 +
        ∑ a, (Families.partialD i (ξ a).val * 0 + Families.partialD j (ξ a).val * 0)) = 0
      simp [z]
    unfold Prescribed.moved vacuumData
    simp only [a, b, c]
  have k := gauge ξ (vacuumData Λ) q
  rwa [fixed] at k

end coefficients

#print axioms flow_value
#print axioms flow_inverse
#print axioms flow_step
#print axioms moved_metric
#print axioms moved_observer
#print axioms gauge
#print axioms gauge_solves
#print axioms gauge_vacuum
end
end ToposProof.Gravity.Relative.First
