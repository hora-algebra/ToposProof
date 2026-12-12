import GR.PathForms

/-!
# Tensor algebra on path tuples

Products concatenate the slots. Permutations and finite real linear
combinations preserve the simultaneous fan law. No choice of a basis
or of a smooth presentation of the space is used.
-/
noncomputable section
namespace GR.Synthetic
open Fan
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage} {K L H : Type} {m n : ℕ}

def PathTuple.select (z : PathTuple X K A) (r : L → K) : PathTuple X L A :=
  ⟨z.atPoint,z.paths ∘ r,fun i => z.based (r i)⟩

namespace Tensor
variable [Fintype K] [DecidableEq K]

def relabel [Fintype L] [DecidableEq L] (a : Tensor X K) (σ : K ≃ L) : Tensor X L := by
  refine ⟨⟨fun A z => a.val.val A (z.select σ), fun _ _ φ z =>
    a.val.property _ _ φ (z.select σ)⟩,?_⟩
  intro A N _ h x c v
  refine (a.property h x (c ∘ σ) (v ∘ σ)).trans ?_
  rw [← (σ.symm.arrowCongr (Equiv.refl N)).sum_comp
    (fun r : K → N => (∏ k, (c ∘ σ) k (r k)) *
      a.val.val A (.of x (fun k => (v ∘ σ) k (r k))))]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg (· * a.val.val A (.of x (fun k => v (σ k) (r (σ k)))))
    (Equiv.prod_comp σ (fun k => c k (r k)))

def permute (a : Tensor X K) (σ : Equiv.Perm K) : Tensor X K := a.relabel σ

def concatenate (a : Tensor X (Fin m)) (b : Tensor X (Fin n)) : Tensor X (Fin (m+n)) := by
  let left : Fin m → Fin (m+n) := Fin.castAdd n
  let right : Fin n → Fin (m+n) := Fin.natAdd m
  refine ⟨⟨fun A z =>
    a.val.val A (z.select left) * b.val.val A (z.select right), ?_⟩,?_⟩
  · intro A B φ z
    exact (map_mul φ.hom _ _).trans (congrArg₂ (· * ·)
      (a.val.property A B φ (z.select left)) (b.val.property A B φ (z.select right)))
  intro A L _ h x c v
  refine (congrArg₂ (· * ·) (a.property h x (c ∘ left) (v ∘ left))
    (b.property h x (c ∘ right) (v ∘ right))).trans ?_
  rw [Finset.sum_mul_sum,← (Fin.appendEquiv m n).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_add]
  change _ = _ * (a.val.val A (.of x (fun k => v (left k) (Fin.append r s (left k)))) *
    b.val.val A (.of x (fun k => v (right k) (Fin.append r s (right k)))))
  simp only [Fin.appendEquiv_apply,left,right,Fin.append_left,Fin.append_right,Function.comp_apply]
  ring

def weighted [Fintype H] (w : H → ℝ) (a : H → Tensor X K) : Tensor X K := by
  refine ⟨⟨fun A z => ∑ j, A.scalar (w j) * (a j).val.val A z, ?_⟩,?_⟩
  · intro A B φ z
    simp only [map_sum,map_mul,φ.real,(a _).val.property _ _ φ]
  intro A L _ h x c v
  simp only [(a _).property h x c v,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem permute_pull (h : Fans Y) (f : Morph X Y) (a : Tensor Y K) (σ : Equiv.Perm K) :
    pull h f (permute a σ) = permute (pull h f a) σ := rfl

theorem concatenate_pull (h : Fans Y) (f : Morph X Y)
    (a : Tensor Y (Fin m)) (b : Tensor Y (Fin n)) :
    pull h f (concatenate a b) = concatenate (pull h f a) (pull h f b) := rfl

theorem weighted_pull [Fintype H] (h : Fans Y) (f : Morph X Y) (w : H → ℝ)
    (a : H → Tensor Y K) : pull h f (weighted w a) = weighted w (fun j => pull h f (a j)) := rfl

end Tensor
end GR.Synthetic
