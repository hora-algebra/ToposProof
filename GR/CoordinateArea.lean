import GR.ZeroForms
import GR.ExteriorProduct
import Mathlib.GroupTheory.Perm.Fin

/-!
# A sign and normalization check for exterior products

The product of two coordinate differentials returns the signed minor
on arbitrary infinitesimal paths, even at nonreduced stages.
-/
noncomputable section
namespace GR.Synthetic.Form
open GR.Smooth Equiv
variable {X : Space} {A : Stage} {I : Type} [Fintype I] [DecidableEq I] {U : Domain I}

private theorem permutations_two {E : Type} [AddCommMonoid E] (f : Perm (Fin 2) → E) :
    ∑ σ, f σ = f 1 + f (swap 0 1) := by
  rw [← Perm.decomposeFin.symm.sum_comp,Fintype.sum_prod_type,Fin.sum_univ_two]
  have e : (default : Perm (Fin 1)) = 1 := Subsingleton.elim _ _
  simp only [Fintype.sum_unique,e,Perm.decomposeFin_symm_of_one,swap_self]
  rfl

theorem wedge_one (a b : Form X 1) (z : PathTuple X (Fin 2) A) :
    (wedge a b).val.val.val A z =
      a.val.val.val A (z.select (fun _ => 0)) * b.val.val.val A (z.select (fun _ => 1)) -
      a.val.val.val A (z.select (fun _ => 1)) * b.val.val.val A (z.select (fun _ => 0)) := by
  rw [wedge_apply,permutations_two]
  have l : (Fin.castAdd 1 : Fin 1 → Fin 2) = fun _ => 0 :=
    funext fun i => by fin_cases i; rfl
  have r : (Fin.natAdd 1 : Fin 1 → Fin 2) = fun _ => 1 :=
    funext fun i => by fin_cases i; rfl
  have one : normalization 1 1 = 1 := by norm_num [normalization]
  have p : parity (1 : Perm (Fin 2)) = 1 := by simp [parity]
  rw [one,p,parity_swap (show (0 : Fin 2) ≠ 1 by decide)]
  simp only [l,r,Function.comp_def,Perm.one_apply,swap_apply_left,swap_apply_right,
    one_mul,map_one,map_neg,neg_one_mul,sub_eq_add_neg]

def dx (U : Domain I) (i : I) : Form (openSpace U) 1 :=
  exterior (scalar (smoothEquiv U (coord U i)))

theorem area (i j : I) (x : Pt U A) (v : Fin 2 → I → A.ring) :
    (wedge (dx U i) (dx U j)).val.val.val A (Tensor.frameAt x v) =
      v 0 i * v 1 j - v 1 i * v 0 j := by
  rw [wedge_one]
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (d_coordinate i x (v 0)) (d_coordinate j x (v 1)))
    (congrArg₂ (· * ·) (d_coordinate i x (v 1)) (d_coordinate j x (v 0)))

end GR.Synthetic.Form
