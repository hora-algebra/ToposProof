import GR.TensorProduct

/-!
# Exterior product of path forms

Take the signed sum over all permutations of the concatenated tuple,
dividing by the factorials of the two degrees. These constants come
from the real scalar map at the stage. The proof pairs summands with
opposite signs when two input paths coincide.
-/
noncomputable section
namespace GR.Synthetic.Form
open Equiv
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage} {m n : ℕ}

def parity {K : Type} [Fintype K] [DecidableEq K] (σ : Perm K) : ℝ :=
  ((Perm.sign σ : ℤ) : ℝ)

theorem parity_mul {K : Type} [Fintype K] [DecidableEq K] (σ τ : Perm K) :
    parity (σ * τ) = parity σ * parity τ := by
  simp [parity]

theorem parity_swap {K : Type} [Fintype K] [DecidableEq K] {i j : K} (h : i ≠ j) :
    parity (swap i j) = -1 := by simp [parity, Perm.sign_swap h]

def normalization (m n : ℕ) : ℝ := ((m.factorial : ℝ) * n.factorial)⁻¹

def alternate (c : ℝ) (a : Tensor X (Fin n)) : Form X n := by
  refine ⟨Tensor.weighted (fun σ => c * parity σ) (Tensor.permute a),?_⟩
  intro A z i j e h
  change (∑ σ : Perm (Fin n), A.scalar (c * parity σ) * a.val.val A (z.select σ)) = 0
  refine Finset.sum_involution (fun σ _ => swap i j * σ) ?_
    (fun _ _ _ => (not_congr swap_mul_eq_iff).mpr h)
    (fun _ _ => Finset.mem_univ _) (fun σ _ => swap_mul_involutive i j σ)
  intro σ _
  have k : z.select (swap i j * σ) = z.select σ :=
    PathTuple.ext rfl (fun l => apply_swap_eq_self e (σ l))
  rw [k,parity_mul,parity_swap h,neg_one_mul,mul_neg,map_neg,neg_mul,add_neg_cancel]

def wedge (a : Form X m) (b : Form X n) : Form X (m+n) :=
  alternate (normalization m n) (Tensor.concatenate a.val b.val)

theorem wedge_apply (a : Form X m) (b : Form X n) (z : PathTuple X (Fin (m+n)) A) :
    (wedge a b).val.val.val A z = ∑ σ : Perm (Fin (m+n)),
      A.scalar (normalization m n * parity σ) *
        (a.val.val.val A (z.select (σ ∘ Fin.castAdd n)) *
          b.val.val.val A (z.select (σ ∘ Fin.natAdd m))) := rfl

theorem pull_wedge (h : Fans Y) (f : Morph X Y) (a : Form Y m) (b : Form Y n) :
    pull h f (wedge a b) = wedge (pull h f a) (pull h f b) := rfl

theorem alternate_perm (a : Tensor X (Fin n)) (c : ℝ)
    (z : PathTuple X (Fin n) A) (τ : Perm (Fin n)) :
    (alternate c a).val.val.val A (z.select τ) =
      A.scalar (parity τ) * (alternate c a).val.val.val A z := by
  have sq : parity τ * parity τ = 1 := by
    unfold parity
    rw [← Int.cast_mul,← Units.val_mul,Int.units_mul_self]
    simp
  change (∑ σ : Perm (Fin n), A.scalar (c * parity σ) * a.val.val A (z.select (τ * σ : Perm (Fin n)))) =
    A.scalar (parity τ) * ∑ σ : Perm (Fin n), A.scalar (c * parity σ) * a.val.val A (z.select σ)
  conv_rhs =>
    rw [← Equiv.sum_comp (Equiv.mulLeft τ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change _ = A.scalar (parity τ) * (A.scalar (c * parity (τ * σ)) * a.val.val A (z.select (τ * σ : Perm (Fin n))))
  rw [← mul_assoc,← map_mul,parity_mul]
  have e : parity τ * (c * (parity τ * parity σ)) = c * parity σ := by
    rw [mul_left_comm,← mul_assoc (parity τ),sq,one_mul]
  rw [e]

end GR.Synthetic.Form
