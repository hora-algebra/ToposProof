import GR.ExteriorDerivative

/-!
# Scalars, zero-forms and differentiation along a single path

The empty tuple keeps its base. In degree zero the alternating sum
for the exterior derivative is exactly the coefficient of the input
path in the smooth line, at an arbitrary stage.
-/
noncomputable section
namespace GR.Synthetic.Form
open GR.Smooth Fan
universe u
variable {X : Space.{u}} {I : Type} [Fintype I] {U : Domain I} {A : Stage}

def scalar (f : Scalar X) : Form X 0 := by
  refine ⟨⟨⟨fun A z => f.val A z.atPoint,fun A B φ z => f.property A B φ z.atPoint⟩,?_⟩,?_⟩
  · intro A L _ h x c v
    change f.val A x = ∑ i : Fin 0 → L, (∏ k, c k (i k)) * f.val A x
    simp
  · intro A z i
    exact Fin.elim0 i

def scalarEquiv (X : Space.{u}) : Scalar X ≃ Form X 0 where
  toFun := scalar
  invFun a := ⟨fun A x => a.val.val.val A (.of x Fin.elim0),fun A B φ x =>
    (a.val.val.property A B φ (.of x Fin.elim0)).trans
      (congrArg (a.val.val.val B) (PathTuple.ext rfl fun k => Fin.elim0 k))⟩
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext A z
    exact congrArg (a.val.val.val A) (PathTuple.ext (z:=(.of z.atPoint Fin.elim0)) (w:=z)
      rfl (fun k => Fin.elim0 k))

variable [DecidableEq I]

theorem d_scalar (f : Functions U) (x : Pt U A) (v : I → A.ring) :
    (exterior (scalar f)).val.val.val A (Tensor.frameAt x (fun _ => v)) =
      (f.val A.tangent (liftPoint x v)).snd := by
  have eq : (exterior (scalar f)).val = Tensor.assemble (fun r : Fin 1 → I =>
      Synthetic.diff (r 0) f) := by
    apply (Tensor.basis U (Fin 1)).injective
    funext r
    change Tensor.read (exterior (scalar f)).val r =
      Tensor.read (Tensor.assemble _) r
    let : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
    rw [read_exterior,Tensor.read_assemble,Fintype.sum_unique]
    change (-1 : Functions U) ^ (0 : Fin 1).val * Synthetic.diff (r 0) f = _
    rw [Fin.val_zero,pow_zero,one_mul]
  rw [eq,Tensor.assemble_apply,← (Equiv.funUnique (Fin 1) I).symm.sum_comp]
  obtain ⟨g,rfl⟩ := (smoothEquiv U).surjective f
  change _ = slope (realize g) x v
  rw [slope_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_unique,diff_eq]
  rfl

theorem d_coordinate (i : I) (x : Pt U A) (v : I → A.ring) :
    (exterior (scalar (smoothEquiv U (coord U i)))).val.val.val A
      (Tensor.frameAt x (fun _ => v)) = v i := by
  rw [d_scalar,smooth_eval,A.tangent.projections]
  rfl

end GR.Synthetic.Form
