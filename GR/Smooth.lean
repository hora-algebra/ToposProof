import GR.Descent
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Smooth real coordinate patches. A function is defined only on the
specified open domain. Its temporary extension has no effect on any
derivative taken at an interior point. -/
noncomputable section
namespace GR.Smooth
open scoped ContDiff Topology
open Set Filter

structure Domain (I : Type) [Fintype I] where
  carrier : Set (I → ℝ)
  isOpen : IsOpen carrier

variable {I : Type} [Fintype I]
abbrev Point (U : Domain I) := ↥U.carrier

def extFn {U : Domain I} (f : Point U → ℝ) : (I → ℝ) → ℝ :=
  Function.extend Subtype.val f 0

@[simp] theorem ext_val {U : Domain I} (f : Point U → ℝ) (x : Point U) :
    extFn f x.val = f x :=
  Subtype.val_injective.extend_apply f 0 x

variable (U : Domain I)

def ringOf : Subring (Point U → ℝ) where
  carrier := { f | ContDiffOn ℝ ∞ (extFn f) U.carrier }
  zero_mem' := (contDiffOn_const (c := (0:ℝ))).congr fun x hx => ext_val _ ⟨x,hx⟩
  one_mem' := (contDiffOn_const (c := (1:ℝ))).congr fun x hx => ext_val _ ⟨x,hx⟩
  add_mem' := by
    intro f g hf hg
    change ContDiffOn ℝ ∞ (extFn f) U.carrier at hf
    change ContDiffOn ℝ ∞ (extFn g) U.carrier at hg
    refine (hf.add hg).congr ?_
    rintro x hx
    rw [ext_val _ (⟨x,hx⟩ : Point U), ext_val f ⟨x,hx⟩, ext_val g ⟨x,hx⟩]
    rfl
  mul_mem' := by
    intro f g hf hg
    change ContDiffOn ℝ ∞ (extFn f) U.carrier at hf
    change ContDiffOn ℝ ∞ (extFn g) U.carrier at hg
    refine (hf.mul hg).congr ?_
    rintro x hx
    rw [ext_val _ (⟨x,hx⟩ : Point U), ext_val f ⟨x,hx⟩, ext_val g ⟨x,hx⟩]
    rfl
  neg_mem' := by
    intro f hf
    change ContDiffOn ℝ ∞ (extFn f) U.carrier at hf
    refine hf.neg.congr ?_
    intro x hx
    rw [ext_val _ (⟨x,hx⟩ : Point U), ext_val f ⟨x,hx⟩]
    rfl

abbrev Fn := ↥(ringOf U)

def mk (f : (I → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U.carrier) : Fn U :=
  ⟨fun x => f x.val, hf.congr fun x hx => ext_val _ (⟨x,hx⟩ : Point U)⟩

def C : ℝ →+* Fn U where
  toFun r := mk U (fun _ => r) contDiffOn_const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def coord (i : I) : Fn U :=
  mk U (fun x => x i) (contDiff_apply ℝ (fun _ : I => ℝ) i).contDiffOn

variable {U}

def eval (x : Point U) : Fn U →+* ℝ where
  toFun f := f.val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem ext {u v : Fn U} (h : ∀ x, eval x u = eval x v) : u = v :=
  Subtype.ext (funext h)

theorem smooth (f : Fn U) : ContDiffOn ℝ ∞ (extFn f.val) U.carrier := f.property

theorem diff (f : Fn U) (x : Point U) : DifferentiableAt ℝ (extFn f.val) x.val :=
  ((smooth f).contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp)

theorem local_ext (f : Fn U) {F : (I → ℝ) → ℝ}
    (h : ∀ x : Point U, eval x f = F x.val) (x : Point U) :
    extFn f.val =ᶠ[𝓝 x.val] F := by
  filter_upwards [U.isOpen.mem_nhds x.property] with y hy
  exact (ext_val _ (⟨y,hy⟩ : Point U)).trans (h ⟨y,hy⟩)

theorem derivative_ext (f : Fn U) {F : (I → ℝ) → ℝ}
    (h : ∀ x : Point U, eval x f = F x.val) (x : Point U) :
    fderiv ℝ (extFn f.val) x.val = fderiv ℝ F x.val :=
  (local_ext f h x).fderiv_eq

variable [DecidableEq I]

def dir (i : I) : I → ℝ := Pi.single i 1

def d (i : I) (f : Fn U) : Fn U :=
  mk U (fun x => fderiv ℝ (extFn f.val) x (dir i))
    (((contDiffOn_infty_iff_fderiv_of_isOpen U.isOpen).mp (smooth f)).2.clm_apply contDiffOn_const)

theorem d_apply (i : I) (f : Fn U) (x : Point U) :
    eval x (d i f) = fderiv ℝ (extFn f.val) x.val (dir i) := rfl

theorem d_mk (i : I) (F : (I → ℝ) → ℝ) (h : ContDiffOn ℝ ∞ F U.carrier) (x : Point U) :
    eval x (d i (mk U F h)) = fderiv ℝ F x.val (dir i) := by
  rw [d_apply, derivative_ext (mk U F h) (F:=F) (fun _ => rfl)]

theorem d_coord (i j : I) :
    d i (coord U j) = if i = j then 1 else 0 := by
  apply ext
  intro x
  unfold coord
  rw [d_mk, (hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I => ℝ) j x.val).fderiv]
  simp [dir, Pi.single_apply, apply_ite (eval x), eq_comm]

theorem d_const (i : I) (r : ℝ) : d i (C U r) = 0 := by
  apply ext
  intro x
  change eval x (d i (mk U (fun _ => r) contDiffOn_const)) = _
  rw [d_mk, fderiv_fun_const]
  simp

theorem second (i j : I) (f : Fn U) (x : Point U) :
    eval x (d i (d j f)) = fderiv ℝ (fderiv ℝ (extFn f.val)) x.val (dir i) (dir j) := by
  have H := (contDiffOn_infty_iff_fderiv_of_isOpen U.isOpen).mp (smooth f) |>.2
  have H' := (H.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp)
  rw [d_apply, derivative_ext (d j f) (F:=fun y => fderiv ℝ (extFn f.val) y (dir j))
    (fun _ => rfl) x, fderiv_clm_apply H' (differentiableAt_const (dir j))]
  simp

theorem partials : Partial (d (U:=U)) where
  add i f g := by
    refine ext fun x => ?_
    rw [d_apply, derivative_ext (f+g) (F:=extFn f.val + extFn g.val)
      (fun y => by simp only [Pi.add_apply, ext_val]; rfl), fderiv_add (diff f x) (diff g x)]
    rfl
  mul i f g := by
    refine ext fun x => ?_
    rw [d_apply, derivative_ext (f*g) (F:=extFn f.val * extFn g.val)
      (fun y => by simp only [Pi.mul_apply, ext_val]; rfl), fderiv_mul (diff f x) (diff g x)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ext_val, map_add, map_mul, d_apply]
    change eval x f * _ + eval x g * _ = _
    ring
  comm i j f := by
    refine ext fun x => ?_
    rw [second, second]
    exact ((smooth f).contDiffAt (U.isOpen.mem_nhds x.property)).isSymmSndFDerivAt
      (by simp) (dir i) (dir j)

def asPatch (U : Domain I) : Patch I := ⟨Fn U, d, partials⟩

end GR.Smooth
