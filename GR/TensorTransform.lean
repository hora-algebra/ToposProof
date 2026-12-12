import GR.TensorBasis

/-!
# Tensoriality is induced by the action on paths

Differentiate a scalar through a generic coordinate path. Applying the
ordinary projection to the output gives the Jacobian. The entire formula
for pullback follows for any number of covariant slots.
-/

noncomputable section
namespace GR.Synthetic.Tensor
open GR.Smooth Fan TrivSqZeroExt

variable {A : Stage} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {U : Domain I} {V : Domain J} {W : Domain I}

def jac (F : Morph (openSpace U) (openSpace V)) (a : J) (i : I) : Functions U :=
  diff i (restrict F (smoothEquiv V (coord V a)))

omit [DecidableEq J] in
theorem jac_point (F : Morph (openSpace U) (openSpace V)) (x : Pt U A) (a : J) (i : I) :
    ((F.app (liftPoint x (axis i))).val a).snd = (jac F a i).val A x :=
  congrArg snd (A.tangent.projections (F.app (liftPoint x (axis i))).property a).symm

theorem read_pull (F : Morph (openSpace U) (openSpace V)) (s : Tensor (openSpace V) K)
    (i : K → I) :
    read (pull (chart_fans V) F s) i =
      ∑ j : K → J, (∏ k, jac F (j k) (i k)) * restrict F (read s j) := by
  apply Subtype.ext
  funext A x
  let z := ((standard U i).app x).along F
  change s.val.val A z = character (X:=openSpace U) x _
  have e : s.val.val A z = (assemble (read s)).val.val A z := by rw [assemble_read]
  rw [e, map_sum]
  change ∑ j : K → J, (∏ k, velocity z k (j k)) * (read s j).val A z.atPoint = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_prod]
  exact congrArg (· * (read s j).val A z.atPoint)
    (Finset.prod_congr rfl fun k _ => jac_point F x (j k) (i k))

theorem jac_eq (F : Morph (openSpace W) (openSpace U))
    (r : Restriction (patch U) (patch W)) (hf : r.f = restrict F) (a i : I) :
    jac F a i = r.J a i := by
  change (patch W).d i ((restrict F) (smoothEquiv U (coord U a))) = _
  rw [← hf, r.chart.chain]
  change ∑ j, r.J j i * r.f (diff j (smoothEquiv U (coord U a))) = _
  simp [diff_eq, d_coord, apply_ite (smoothEquiv U), apply_ite r.f]

def two {D : Type*} (i j : D) : Bool → D := fun b => if b then i else j

def matrix (U : Domain I) : Tensor (openSpace U) Bool ≃ (I → I → Functions U) where
  toFun s i j := read s (two i j)
  invFun c := assemble (fun i => c (i true) (i false))
  left_inv s := by
    have e (i : Bool → I) : two (i true) (i false) = i :=
      funext fun b => by cases b <;> rfl
    simp only [e, assemble_read]
  right_inv c := by simp only [read_assemble]; rfl

private def twoEquiv (I : Type) : (Bool → I) ≃ I × I where
  toFun f := (f true, f false)
  invFun p := two p.1 p.2
  left_inv f := funext fun b => by cases b <;> rfl
  right_inv _ := rfl

theorem matrix_pull (F : Morph (openSpace W) (openSpace U))
    (r : Restriction (patch U) (patch W)) (hf : r.f = restrict F) (s : Tensor (openSpace U) Bool) :
    matrix W (pull (chart_fans U) F s) = GR.pull r.f r.J (matrix U s) := by
  funext i j
  change read (pull (chart_fans U) F s) (two i j) = _
  rw [read_pull, ← Equiv.sum_comp (twoEquiv I).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_bool, jac_eq F r hf, jac_eq F r hf, ← hf]
  rfl

theorem matrix_apply (g : I → I → Functions U) (x : Pt U A) (v w : I → A.ring) :
    ((matrix U).symm g).val.val A (frameAt x (two v w)) =
      ∑ i, ∑ j, v i * w j * (g i j).val A x := by
  change (assemble (fun i : Bool → I => g (i true) (i false))).val.val A _ = _
  rw [assemble_apply, ← Equiv.sum_comp (twoEquiv I).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_bool]
  rfl

end GR.Synthetic.Tensor
