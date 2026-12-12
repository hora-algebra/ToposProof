import GR.PathForms
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Real fibres of path forms

The comparison with continuous alternating maps uses only the
coordinate expansion of a multilinear map. Continuity of the
reconstruction of an alternating map follows from the finite family
of its coordinate values. This also treats rank zero.
-/
noncomputable section
namespace GR.Synthetic.Form
open GR.Smooth Fan
open scoped ContDiff
variable {I : Type} [Fintype I] {n : ℕ} {U : Domain I}

abbrev Alt (I : Type) [Fintype I] (n : ℕ) := (I → ℝ) [⋀^Fin n]→L[ℝ] ℝ

private def contract (c : (Fin n → I) → ℝ) : (Fin n → (I → ℝ)) →ₘₗ[ℝ] ℝ :=
  ∑ r : Fin n → I, (MultilinearMap.mkPiRing ℝ (Fin n) (c r)).compLinearMap
    (fun k => LinearMap.proj (r k))

private theorem contract_apply (c : (Fin n → I) → ℝ) (v : Fin n → I → ℝ) :
    contract c v = ∑ r, (∏ k, v k (r k)) * c r := by
  simp only [contract, sum_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, LinearMap.proj_apply, smul_eq_mul]

private theorem contract_cont (c : (Fin n → I) → ℝ) :
    Continuous (fun v => contract c v) := by
  simp only [contract_apply]
  fun_prop

variable [DecidableEq I]

theorem expand_alt (a : Alt I n) (v : Fin n → I → ℝ) :
    a v = ∑ r : Fin n → I, (∏ k, v k (r k)) * a (fun k => dir (r k)) := by
  have e (k : Fin n) : ∑ i, v k i • dir i = v k := by
    funext i
    simp [Finset.sum_apply, dir, Pi.single_apply, mul_ite]
  let L := a.toAlternatingMap.toMultilinearMap
  have p := L.map_sum (fun k i => v k i • dir i)
  simp only [e, MultilinearMap.map_smul_univ, RingHom.id_apply, smul_eq_mul] at p
  exact p

def components (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Alt I n →ₗ[ℝ] ((Fin n → I) → ℝ) where
  toFun a r := a (fun k => dir (r k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem components_injective : Function.Injective (components I n) := by
  intro a b e
  ext v
  rw [expand_alt a,expand_alt b]
  exact Finset.sum_congr rfl fun r _ => congrArg (fun t => (∏ k, v k (r k)) * t)
    (congrFun e r)

theorem reconstruct :
    ∃ g : ((Fin n → I) → ℝ) →L[ℝ] Alt I n, ∀ a, g (components I n a) = a := by
  obtain ⟨g,e⟩ := (components I n).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr components_injective)
  exact ⟨LinearMap.toContinuousLinearMap g,fun a =>
    congrArg (fun L : Alt I n →ₗ[ℝ] Alt I n => L a) e⟩

theorem smooth_iff (f : (I → ℝ) → Alt I n) :
    ContDiffOn ℝ ∞ f U.carrier ↔
      ∀ r : Fin n → I, ContDiffOn ℝ ∞ (fun x => f x (fun k => dir (r k))) U.carrier := by
  constructor
  · exact fun h r => (ContinuousAlternatingMap.apply ℝ (I → ℝ) ℝ
      (fun k => dir (r k))).contDiff.comp_contDiffOn h
  · intro h
    obtain ⟨g,e⟩ := reconstruct (I:=I) (n:=n)
    have c : ContDiffOn ℝ ∞ (fun x => components I n (f x)) U.carrier := contDiffOn_pi.mpr h
    exact (g.contDiff.comp_contDiffOn c).congr (fun x _ => (e (f x)).symm)

private def weights (a : Tensor (openSpace U) (Fin n)) (x : Point U) (r : Fin n → I) :=
  character (X:=openSpace U) (bodyPoint x) (Tensor.read a r)

private theorem contract_eq (a : Tensor (openSpace U) (Fin n)) (x : Point U)
    (v : Fin n → I → ℝ) : contract (weights a x) v = value a x v := by
  rw [contract_apply]
  unfold value
  conv_rhs => rw [← Tensor.assemble_read a]
  rfl

def fibre (a : Form (openSpace U) n) (x : Point U) : Alt I n where
  toMultilinearMap := contract (weights a.val x)
  cont := contract_cont _
  map_eq_zero_of_eq' v i j e ne := by
    change contract _ v = 0
    rw [contract_eq]
    apply a.property (Tensor.frameAt (bodyPoint x) v) _ ne
    change (toTangent (bodyPoint x) (v i)).val = (toTangent (bodyPoint x) (v j)).val
    rw [e]

theorem fibre_apply (a : Form (openSpace U) n) (x : Point U) (v : Fin n → I → ℝ) :
    fibre a x v = value a.val x v := contract_eq a.val x v

end GR.Synthetic.Form
