import GR.TensorProduct
import GR.FormDescent

/-!
# Electromagnetic two-forms as covariant tensors

The first form argument occupies the true slot and the second the
false slot of a bilinear tensor. Relabeling commutes with all pullbacks.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth Fan
open scoped ContDiff _root_.Manifold
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {K L : Type}
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

theorem Tensor.relabel_pull (h : Fans Y) (f : Morph X Y) (a : Tensor Y K) (σ : K ≃ L) :
    Tensor.pull h f (a.relabel σ) = (Tensor.pull h f a).relabel σ := rfl

namespace Form

def slots : Fin 2 ≃ Bool where
  toFun i := decide (i = 0)
  invFun b := if b then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

def pairing (a : Form X 2) : Bilinear X := a.val.relabel slots

def indices {I : Type} (i j : I) : Fin 2 → I := Tensor.two i j ∘ slots

variable {I : Type} [Fintype I] [DecidableEq I] {U : Domain I}

def entries (a : Form (openSpace U) 2) (i j : I) :=
  Tensor.read a.val (indices i j)

theorem pairing_entries (a : Form (openSpace U) 2) :
    Tensor.matrix U (pairing a) = entries a := rfl

theorem entries_read (a : Form (openSpace U) 2) (r : Fin 2 → I) :
    Tensor.read a.val r = entries a (r 0) (r 1) := by
  have e : r = indices (r 0) (r 1) := funext fun i => by fin_cases i <;> rfl
  exact congrArg (Tensor.read a.val) e

theorem entries_skew (a : Form (openSpace U) 2) (i j : I) :
    entries a i j = -entries a j i := by
  apply (smoothEquiv U).symm.injective
  apply GR.Smooth.ext
  intro x
  rw [entries,entries,map_neg,map_neg,component_at,component_at]
  let b := (ordinary a x.val).toAlternatingMap
  let v := fun k => dir (indices j i k)
  have e : (fun k => dir (indices i j k)) = v ∘ Equiv.swap 0 1 := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact b.map_swap v (by decide : (0 : Fin 2) ≠ 1)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

theorem pairing_chart (a : Form (Spacetime.glued I M) 2) (q : M) :
    (Spacetime.bilinear I M (pairing a)).val q = entries (chart a q) := rfl

end Form
end GR.Synthetic
