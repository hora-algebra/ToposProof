import GR.PathTensor

/-!
# Coordinate theorem for covariant tensors of arbitrary finite rank

Evaluation on a tuple of coordinate paths recovers the components.
Multilinearity and gluing reconstruct every value from those components.
The proof works at every smooth test algebra, including rings with
nilpotents, and allows no slots or no coordinate directions.
-/
noncomputable section
namespace GR.Synthetic.Tensor
open GR.Smooth Fan TrivSqZeroExt

variable {A : Stage} {I K L : Type} [Fintype I] {U : Domain I}

theorem chart_fans (U : Domain I) : Fans (openSpace U) := fun _ _ => chart_limits U _

def frameAt (x : Pt U A) (v : K → I → A.ring) : PathTuple (openSpace U) K A :=
  .of x (fun k => toTangent x (v k))

def velocity (z : PathTuple (openSpace U) K A) (k : K) (i : I) : A.ring :=
  (z.paths k |>.val i).snd

theorem velocity_change (z : PathTuple (openSpace U) K A) {B : Stage} (φ : Arrow A B)
    (k : K) (i : I) :
    velocity (z.change φ) k i = φ.hom (velocity z k i) :=
  congrArg snd (φ.tangent_apply ((z.paths k).val i))

theorem velocity_of (x : Pt U A) (v : K → TangentAt (openSpace U) x) (k : K) (i : I) :
    velocity (.of x v) k i = coords x (v k) i := rfl

variable [Fintype K] [DecidableEq K]

def assemble (c : (K → I) → Functions U) : Tensor (openSpace U) K := by
  refine ⟨⟨fun A z => ∑ i : K → I, (∏ k, velocity z k (i k)) * (c i).val A z.atPoint, ?_⟩, ?_⟩
  · intro A B φ z
    change _ = ∑ i : K → I, (∏ k, velocity (z.change φ) k (i k)) *
      (c i).val B ((openSpace U).map φ z.atPoint)
    simp only [map_sum, map_mul, map_prod, velocity_change, (c _).property _ _ φ]
  · intro A L _ h x b v
    have expansion (i : K → I) :
        (∏ k, coords x (combine h (b k) (v k)) (i k)) =
        ∑ j : K → L, (∏ k, b k (j k)) * ∏ k, coords x (v k (j k)) (i k) := by
      simp only [combine_coords, Fintype.prod_sum, Finset.prod_mul_distrib]
    simp only [velocity_of, expansion, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    rfl

theorem assemble_apply (c : (K → I) → Functions U) (x : Pt U A) (v : K → I → A.ring) :
    (assemble c).val.val A (frameAt x v) =
      ∑ i : K → I, (∏ k, v k (i k)) * (c i).val A x := rfl

variable [DecidableEq I]

def standard (U : Domain I) (i : K → I) : Morph (openSpace U) (tuples (openSpace U) K) where
  app x := frameAt x (fun k => axis (i k))
  natural {A B} φ x := by
    refine PathTuple.ext rfl fun k => ?_
    apply Subtype.ext
    funext j
    refine (φ.tangent_apply _).trans ?_
    apply TrivSqZeroExt.ext
    · rfl
    · change φ.hom (axis (i k) j) = axis (i k) j
      unfold axis
      split
      · exact map_one _
      · exact map_zero _

def read (s : Tensor (openSpace U) K) (i : K → I) : Functions U :=
  restrict (standard U i) s.val

theorem assemble_read (s : Tensor (openSpace U) K) : assemble (read s) = s := by
  apply Subtype.ext
  apply Subtype.ext
  funext A z
  have e (k : K) : combine (chart_limits U _) (velocity z k)
      (fun i => toTangent z.atPoint (axis i)) = z.vec k := by
    apply (coords z.atPoint).injective
    funext i
    rw [combine_coords]
    change (∑ j, velocity z k j * axis j i) = velocity z k i
    simp [axis]
  have h := s.property (chart_limits U _) z.atPoint (velocity z)
    (fun _ i => toTangent z.atPoint (axis i))
  simp only [e, PathTuple.of_vec] at h
  exact h.symm

theorem read_assemble (c : (K → I) → Functions U) : read (assemble c) = c := by
  funext i
  apply Subtype.ext
  funext A x
  change (assemble c).val.val A (frameAt x (fun k => axis (i k))) = (c i).val A x
  rw [assemble_apply]
  simp only [axis, Fintype.prod_ite_zero, ← funext_iff, Finset.prod_const_one]
  simp

def basis (U : Domain I) (K : Type) [Fintype K] [DecidableEq K] :
    Tensor (openSpace U) K ≃ ((K → I) → Functions U) where
  toFun := read
  invFun := assemble
  left_inv := assemble_read
  right_inv := read_assemble

end GR.Synthetic.Tensor
