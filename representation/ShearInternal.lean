import representation.ShearExistence
import representation.Criterion

/-! Evaluate the actual retraction formula of the R1 sequent in the
presheaf topos of the integer shear. -/
namespace ToposProof.Representations.Shear
open Presheaf Base Model VectorSyntax
noncomputable section

abbrev A := groupObject representation
abbrev regular := rep (C := Site) ()

def axisPredicate : Map A.space (truthValues Site) where
  app v := ⟨fun _ => (show Plane from v).2 = 0, fun _ _ h => h⟩
  natural _ _ := rfl

abbrev params : A.symbols.model.Env (predTy :: ctx) Psh.one :=
  A.symbols.ops.cons (a := predTy) (named axisPredicate)

theorem axis_subspace : Holds (eval subspace params) := by
  apply (hold_meet _ _).mpr
  refine ⟨(holds_iff _).mpr (fun _ _ => rfl), (hold_meet _ _).mpr ⟨?_, ?_⟩⟩
  · apply all_at.mpr
    intro U s x
    apply all_at.mpr
    intro V t y
    apply imp_at.mpr
    intro W u hx
    apply imp_at.mpr
    intro Z w hy
    apply (holds_iff _).mpr
    intro i z
    have px := (holds_iff _).mp hx i (w.app z)
    have py := (holds_iff _).mp hy i z
    change (show Plane from x.app (t.app (u.app (w.app z)))).2 = 0 at px
    change (show Plane from y.app (u.app (w.app z))).2 = 0 at py
    exact (congrArg₂ (· + ·) px py).trans (add_zero _)
  · apply all_at.mpr
    intro U s a
    apply all_at.mpr
    intro V t x
    apply imp_at.mpr
    intro W u hx
    apply (holds_iff _).mpr
    intro i w
    have px := (holds_iff _).mp hx i w
    change (show Plane from x.app (u.app w)).2 = 0 at px
    exact (congrArg ((show ℂ from a.app (t.app (u.app w))) * ·) px).trans (mul_zero _)

theorem regular_cover : Epi (Psh.bang regular) := by
  intro U f g h
  apply Map.ext
  intro i x
  cases x
  exact congrArg (fun t : Map regular U => t.app (i := i) (1 : G)) h

def project (n : ℤ) (x : Plane) : Plane := (x.1 - n*x.2,0)

theorem transport (n m : ℤ) (x : Plane) :
    project (n+m) (T n x) = T n (project m x) := by
  rcases x with ⟨x,y⟩
  apply Prod.ext
  · simp only [project, apply_T, Int.cast_add]
    ring
  · rfl

def projector : Map (Presheaf.prod regular A.space) A.space where
  app p := project (show G from p.1).toAdd p.2
  natural u p := transport (show G from u).toAdd (show G from p.1).toAdd p.2

def localProjection : Map regular (expo A.space A.space) := Presheaf.transpose projector

theorem local_retraction : Holds (eval retracts params) := by
  apply local_at.mpr
  refine ⟨regular, Psh.bang _, regular_cover, localProjection, ?_⟩
  simp only [VectorSyntax.retract, eval, interpBinary, interpBind, hold_meet, hold_every, hold_equal]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · apply Map.ext
    rintro i ⟨⟨g,x⟩,y⟩
    change G at g
    change Plane at x y
    change project (0 + g.toAdd) (T 0 x + y) =
      T 0 (project (0 + g.toAdd) x) + project (0 + g.toAdd) y
    rw [identity, identity]
    apply Prod.ext
    · simp only [project, Prod.fst_add, Prod.snd_add]
      ring
    · exact (zero_add _).symm
  · apply Map.ext
    rintro i ⟨⟨g,a⟩,x⟩
    change G at g
    change ℂ at a
    change Plane at x
    change project (0 + g.toAdd) (a • x) = a • project (0 + g.toAdd) x
    apply Prod.ext
    · simp only [project, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · exact (mul_zero _).symm
  · exact (holds_iff _).mpr (fun _ _ => rfl)
  · apply (hold_imply _ _).mpr
    intro U s h
    rw [equal_pull, hold_equal]
    apply Map.ext
    intro i u
    have p := (holds_iff _).mp h i u
    let x : Plane := (s.app u).2
    let g : G := (s.app u).1
    change x.2 = 0 at p
    change project (0 + g.toAdd) x = x
    exact Prod.ext (by simp [project, p]) p.symm

theorem requirements : Satisfies A.symbols.ops required := by
  intro p h
  simp only [required, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact description_valid _ _ _ | apply A.theoryModel.laws; simp [laws]

theorem fromCriterion (d : Deriv required criterion) :
    Holds (eval VectorSyntax.complements params) := by
  have h := d.sound A.symbols.model A.symbols.ops requirements
  have eq := Splitting.mp_here (all_here h (named axisPredicate)) axis_subspace
  rw [← (hold_equal _ _).mp eq]
  exact local_retraction

#print axioms local_retraction
#print axioms fromCriterion
end
end ToposProof.Representations.Shear
