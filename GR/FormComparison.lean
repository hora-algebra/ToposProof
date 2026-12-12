import GR.FormBasis
import GR.SmoothTransfer

/-!
# Smooth families of real alternating maps and forms on a chart

The ambient extension is used only at points of the open set.
Any smooth family there has a unique lift to all infinitesimal stages.
-/
noncomputable section
namespace GR.Synthetic.Form
open GR.Smooth Fan
open scoped ContDiff
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n : ℕ} {U : Domain I} {V : Domain J}

def ordinary (a : Form (openSpace U) n) : (I → ℝ) → Alt I n :=
  Function.extend Subtype.val (fibre a) 0

theorem ordinary_at (a : Form (openSpace U) n) (x : Point U) :
    ordinary a x.val = fibre a x := Subtype.val_injective.extend_apply (fibre a) 0 x

theorem component_at (a : Form (openSpace U) n) (r : Fin n → I) (x : Point U) :
    eval x ((smoothEquiv U).symm (Tensor.read a.val r)) =
      ordinary a x.val (fun k => dir (r k)) := by
  rw [ordinary_at, fibre_apply]
  exact (read_real _ (bodyPoint x)).symm.trans (read_value a.val x r)

theorem regular (a : Form (openSpace U) n) : ContDiffOn ℝ ∞ (ordinary a) U.carrier := by
  apply (smooth_iff _).mpr
  intro r
  let f := (smoothEquiv U).symm (Tensor.read a.val r)
  refine (smooth f).congr fun x hx => ?_
  exact (component_at a r ⟨x,hx⟩).symm.trans (ext_val f.val ⟨x,hx⟩).symm

theorem ext {a b : Form (openSpace U) n}
    (h : ∀ x : Point U, ordinary a x.val = ordinary b x.val) : a = b := by
  apply Subtype.ext
  apply tensor_ext
  intro x r
  rw [← fibre_apply, ← fibre_apply, ← ordinary_at, ← ordinary_at, h]

variable (U) (f : (I → ℝ) → Alt I n) (hf : ContDiffOn ℝ ∞ f U.carrier)

def liftTensor (hf : ContDiffOn ℝ ∞ f U.carrier) : Tensor (openSpace U) (Fin n) :=
  Tensor.assemble fun r => smoothEquiv U
    (GR.Smooth.mk U (fun x => f x (fun k => dir (r k))) ((smooth_iff f).mp hf r))

theorem lift_tensor_value (x : Point U) (v : Fin n → I → ℝ) :
    value (liftTensor U f hf) x v = f x.val v := by
  unfold value liftTensor
  rw [Tensor.assemble_apply,expand_alt (f x.val)]
  rfl

def lift (hf : ContDiffOn ℝ ∞ f U.carrier) : Form (openSpace U) n :=
  ⟨liftTensor U f hf, of_skew _ (by
    intro x r i j e
    rw [lift_tensor_value, lift_tensor_value]
    exact (f x.val).toAlternatingMap.map_swap _ e)⟩

theorem lift_apply (x : Point U) : ordinary (lift U f hf) x.val = f x.val := by
  rw [ordinary_at]
  ext v
  exact (fibre_apply _ x v).trans (lift_tensor_value U f hf x v)

theorem lift_ordinary (a : Form (openSpace U) n) :
    lift U (ordinary a) (regular a) = a := ext (lift_apply _ _ _)

variable {U}

omit [DecidableEq J] in
theorem real_tuple (F : Map U V) (x : Point U) (v : Fin n → I → ℝ) :
    (Tensor.frameAt (bodyPoint x) v).along (realizeMap F) =
      Tensor.frameAt (bodyPoint (F.atPt x)) (fun k => F.push x (v k)) := by
  apply PathTuple.ext (body_map F x)
  intro k
  apply Subtype.ext
  funext j
  apply TrivSqZeroExt.ext
  · exact congrArg (fun y => y.val j)
      (((Tensor.frameAt (bodyPoint x) v).along (realizeMap F)).based k |>.trans (body_map F x))
  · exact congrFun (tangent_body F x (v k)) j

theorem pull_at (F : Map U V) (b : Form (openSpace V) n) (x : Point U) :
    ordinary (pull (Tensor.chart_fans V) (realizeMap F) b) x.val =
      (ordinary b (F.fn x.val)).compContinuousLinearMap (fderiv ℝ F.fn x.val) := by
  rw [ordinary_at, show F.fn x.val = (F.atPt x).val from rfl,ordinary_at]
  ext v
  rw [fibre_apply]
  change b.val.val.val body ((Tensor.frameAt (bodyPoint x) v).along (realizeMap F)) =
    fibre b (F.atPt x) (fun k => F.push x (v k))
  rw [real_tuple, fibre_apply]
  rfl

end GR.Synthetic.Form
