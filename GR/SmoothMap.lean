import GR.Smooth
import Mathlib.Algebra.DualNumber

/-! Smooth maps on real open sets, with first-order probes and automatic
construction of differential charts for diffeomorphisms. -/
noncomputable section
namespace GR.Smooth
open scoped ContDiff Topology DualNumber
open TrivSqZeroExt

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {U : Domain I} {V : Domain J} {W : Domain K}

/-- An ordinary smooth map. The ambient representative is used only on U. -/
structure Map (U : Domain I) (V : Domain J) where
  fn : (I → ℝ) → (J → ℝ)
  smooth : ContDiffOn ℝ ∞ fn U.carrier
  into : Set.MapsTo fn U.carrier V.carrier

def Map.atPt (F : Map U V) (x : Point U) : Point V := ⟨F.fn x.val,F.into x.property⟩

def Map.pullback (F : Map U V) : Fn V →+* Fn U where
  toFun f := GR.Smooth.mk U (extFn f.val ∘ F.fn) ((GR.Smooth.smooth f).comp F.smooth F.into)
  map_one' := by
    refine ext fun x => ?_
    exact ext_val (1 : Fn V).val (F.atPt x)
  map_zero' := by
    refine ext fun x => ?_
    exact ext_val (0 : Fn V).val (F.atPt x)
  map_add' f g := by
    refine ext fun x => ?_
    change extFn (f.val + g.val) (F.atPt x).val =
      extFn f.val (F.atPt x).val + extFn g.val (F.atPt x).val
    rw [ext_val, ext_val, ext_val]
    rfl
  map_mul' f g := by
    refine ext fun x => ?_
    change extFn (f.val * g.val) (F.atPt x).val =
      extFn f.val (F.atPt x).val * extFn g.val (F.atPt x).val
    rw [ext_val, ext_val, ext_val]
    rfl

theorem Map.pull_apply (F : Map U V) (f : Fn V) (x : Point U) :
    eval x (F.pullback f) = eval (F.atPt x) f := ext_val f.val (F.atPt x)

theorem Map.pull_C (F : Map U V) (r : ℝ) : F.pullback (C V r) = C U r :=
  ext fun x => F.pull_apply _ x

def Map.comp (G : Map V W) (F : Map U V) : Map U W where
  fn := G.fn ∘ F.fn
  smooth := G.smooth.comp F.smooth F.into
  into := G.into.comp F.into

def Map.id (U : Domain I) : Map U U where
  fn := _root_.id
  smooth := contDiff_id.contDiffOn
  into := Set.mapsTo_id _

theorem Map.pull_comp (F : Map U V) (G : Map V W) (f : Fn W) :
    F.pullback (G.pullback f) = (G.comp F).pullback f := by
  refine ext fun x => ?_
  rw [pull_apply, pull_apply, pull_apply]
  rfl

theorem Map.pull_inverse (F : Map U V) (G : Map V U)
    (inv : ∀ x, G.atPt (F.atPt x) = x) (f : Fn U) : F.pullback (G.pullback f) = f := by
  refine ext fun x => ?_
  rw [pull_apply, pull_apply, inv]

theorem Map.derivative (F : Map U V) (f : Fn V) (x : Point U) :
    fderiv ℝ (extFn (F.pullback f).val) x.val =
      (fderiv ℝ (extFn f.val) (F.atPt x).val).comp (fderiv ℝ F.fn x.val) := by
  rw [derivative_ext _ (F:=extFn f.val ∘ F.fn) (fun _ => rfl),
    fderiv_comp x.val (diff f (F.atPt x))
      ((F.smooth.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp))]
  rfl

/-- The tangent map acts on ordinary real vectors. -/
def Map.push (F : Map U V) (x : Point U) (v : I → ℝ) : J → ℝ :=
  fderiv ℝ F.fn x.val v

theorem Map.push_comp (F : Map U V) (G : Map V W) (x : Point U) (v : I → ℝ) :
    (G.comp F).push x v = G.push (F.atPt x) (F.push x v) := by
  unfold push
  change fderiv ℝ (G.fn ∘ F.fn) x.val v = _
  rw [fderiv_comp x.val
    ((G.smooth.contDiffAt (V.isOpen.mem_nhds (F.into x.property))).differentiableAt (by simp))
    ((F.smooth.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp))]
  rfl

theorem Map.push_id (x : Point U) (v : I → ℝ) : (Map.id U).push x v = v := by
  change fderiv ℝ (_root_.id : (I → ℝ) → I → ℝ) x.val v = v
  simp

variable [DecidableEq I] [DecidableEq J]

theorem expand (L : (I → ℝ) →L[ℝ] ℝ) (v : I → ℝ) :
    L v = ∑ i, v i * L (dir i) := by
  have e : (∑ i, v i • dir i) = v := by
    funext i
    simp [Finset.sum_apply, dir, Pi.single_apply, mul_ite]
  calc
    L v = L (∑ i, v i • dir i) := congrArg L e.symm
    _ = _ := by simp [map_sum]

def Map.jac (F : Map U V) (a : J) (i : I) := d i (F.pullback (coord V a))

omit [DecidableEq J] in
theorem Map.jac_apply (F : Map U V) (a : J) (i : I) (x : Point U) :
    eval x (F.jac a i) = F.push x (dir i) a := by
  rw [jac, d_apply, derivative, derivative_ext (coord V a) (F:=fun y => y a) (fun _ => rfl),
    (hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : J => ℝ) a (F.atPt x).val).fderiv]
  rfl

theorem Map.chain (F : Map U V) (i : I) (f : Fn V) :
    d i (F.pullback f) = ∑ a, F.jac a i * F.pullback (d a f) := by
  refine ext fun x => ?_
  rw [d_apply, derivative, map_sum]
  simp only [map_mul, jac_apply, pull_apply, d_apply]
  exact expand (fderiv ℝ (extFn f.val) (F.atPt x).val) (F.push x (dir i))

theorem Map.jac_inverse (F : Map U V) (G : Map V U)
    (inv : ∀ x, G.atPt (F.atPt x) = x) (a b : I) :
    ∑ k, F.pullback (G.jac a k) * F.jac k b = if a = b then 1 else 0 := by
  have h := F.chain b (G.pullback (coord U a))
  rw [F.pull_inverse G inv, d_coord] at h
  rw [show (if a = b then (1 : Fn U) else 0) = (if b = a then 1 else 0) from by
    simp [eq_comm], h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {U' : Domain I}

theorem Map.chart (F : Map U U') (G : Map U' U)
    (hF : ∀ x, G.atPt (F.atPt x) = x)
    (hG : ∀ y, F.atPt (G.atPt y) = y) :
    Chart d d F.pullback F.jac (fun i a => F.pullback (G.jac i a)) := by
  refine ⟨F.chain, fun _ _ _ => partials.comm _ _ _, ?_, F.jac_inverse G hF⟩
  intro a b
  have h := congrArg F.pullback (G.jac_inverse F hG a b)
  simp only [map_sum, map_mul, F.pull_inverse G hF, apply_ite F.pullback, map_one, map_zero] at h
  exact h

theorem Map.field_iff (F : Map U U') (G : Map U' U)
    (hF : ∀ x, G.atPt (F.atPt x) = x) (hG : ∀ y, F.atPt (G.atPt y) = y)
    {g h : I → I → Fn U'} (m : Metric g h) (T : I → I → Fn U') (Λ κ : Fn U') :
    let f := F.pullback
    let g' := pull f F.jac g
    let h' := pullInv f (fun i j => f (G.jac i j)) h
    Field g h (ricci (curvature d (christoffel d g h (C U' (1/2))))) T (C U' (1/2)) Λ κ ↔
    Field g' h' (ricci (curvature d (christoffel d g' h' (C U (1/2)))))
      (pull f F.jac T) (C U (1/2)) (f Λ) (f κ) := by
  have inj : Function.Injective F.pullback := by
    intro x y eq
    rw [← G.pull_inverse F hG x, ← G.pull_inverse F hG y, eq]
  have two : C U' (1/2) + C U' (1/2) = 1 := by
    rw [← map_add, show (1/2 : ℝ) + 1/2 = 1 by norm_num, map_one]
  simpa only [F.pull_C] using
    (field_covariance_iff (t:=T) (Λ:=Λ) (κ:=κ) (F.chart G hF hG) partials m two inj)

end GR.Smooth
