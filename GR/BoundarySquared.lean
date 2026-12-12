import GR.CubicalFaces

/-!
# The boundary of a cubical boundary is zero

The cancellation is in the free abelian group. It holds independently
of Stokes, without assuming that integration detects chains.
-/
noncomputable section
namespace GR.Synthetic.Cubical
variable {X : Space.{0}} {n : ℕ}

theorem opposite_incidence (i : Fin (n+2)) (j : Fin (n+1)) :
    incidence (i.succAbove j) * incidence (j.predAbove i) = -(incidence i * incidence j) := by
  unfold incidence
  rcases le_or_gt i j.castSucc with h | h
  · rw [Fin.succAbove_of_le_castSucc _ _ h,Fin.predAbove_of_le_castSucc _ _ h]
    simp only [Fin.val_succ,Fin.coe_castPred,pow_succ]
    ring
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.predAbove_of_castSucc_lt _ _ h]
    have l : i.val - 1 + 1 = i.val := by omega
    simp only [Fin.val_castSucc,Fin.val_pred]
    have q : (-1 : ℤ) ^ i.val = (-1) ^ (i.val - 1) * (-1) := by rw [← pow_succ,l]
    rw [q]
    ring

namespace Cell
variable (c : Cell X (n+2)) (i : Fin (n+2)) (j : Fin (n+1))

def corner : Chain X n :=
  (FreeAddCommGroup.of ((c.face i true).face j true) -
    FreeAddCommGroup.of ((c.face i true).face j false)) -
  (FreeAddCommGroup.of ((c.face i false).face j true) -
    FreeAddCommGroup.of ((c.face i false).face j false))

theorem corner_swap : c.corner (i.succAbove j) (j.predAbove i) = c.corner i j := by
  unfold corner
  rw [← face_face c i j true true,← face_face c i j false true,
    ← face_face c i j true false,← face_face c i j false false]
  abel

theorem boundary_expansion :
    Cubical.boundary c.boundary = ∑ p : Fin (n+2) × Fin (n+1),
      (incidence p.1 * incidence p.2) • c.corner p.1 p.2 := by
  rw [boundary, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul,map_sub,boundary_cell,boundary_cell,boundary,boundary,
    ← Finset.sum_sub_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← smul_sub,smul_smul]
  rfl

theorem boundary_zero : Cubical.boundary c.boundary = 0 := by
  rw [boundary_expansion]
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2,p.2.predAbove p.1))
    ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨k,l⟩ _
    dsimp only
    rw [opposite_incidence,corner_swap,neg_smul,add_neg_cancel]
  · rintro ⟨k,l⟩ _ _ e
    exact Fin.succAbove_ne k l (congrArg Prod.fst e)
  · rintro ⟨k,l⟩ _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove k l) (Fin.predAbove_predAbove_succAbove k l)

end Cell

theorem boundary_boundary (c : Chain X (n+2)) : boundary (boundary c) = 0 := by
  suffices e : (boundary (n:=n) (X:=X)).comp boundary = 0 from DFunLike.congr_fun e c
  apply FreeAddCommGroup.lift_ext
  intro a
  rw [AddMonoidHom.comp_apply,boundary_cell,Cell.boundary_zero]
  rfl

end GR.Synthetic.Cubical
