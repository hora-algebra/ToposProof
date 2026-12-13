import metatheory.ReplayImage
import metatheory.ReplayKL

/-! Read machine-checked TPW/1 conclusions as categorical statements.
The accepted proofs are computed by reduction in Lean's kernel. -/
namespace ToposProof
open Base Model
universe u v
variable {E : Base.{u,v}} [Topos E] {M : Model E} {g : Ctx} {X Y : E.Obj}
    {a : Ty} {ρ : M.Env g X} {p : Form (a :: g)}

theorem all_at :
    Holds (eval (.bind .all p) ρ) ↔ ∀ {U} (s : E.Hom U X) (x : E.Hom U (M.obj a)),
      Holds (eval p ((ρ.pull s).cons x)) := by
  have h := every_at (eval p (ρ.up a)) (E.ident X)
  simpa only [id_comp, comp_id, eval_pair, eval, interpBind] using h

theorem local_at :
    Holds (eval (.bind .ex p) ρ) ↔
      ∃ (U : E.Obj) (s : E.Hom U X) (_ : Epi s) (x : E.Hom U (M.obj a)),
        Holds (eval p ((ρ.pull s).cons x)) := by
  simp only [eval, interpBind, hold_exists, Locally, eval_pair]

namespace Idempotent
abbrev V (M : Model E) := M.atom 0
abbrev Data (M : Model E) := M.TheoryModel ReplayImage.statement.premises

def act (F : Data M) (x : E.Hom X (V M)) : E.Hom X (V M) :=
  ap (E.bang X ≫ₜ F.ops.get .z) x

/-- The interpreted image predicate permits a preimage on an epi cover.
It coincides with the fixed-point predicate at every stage. -/
theorem image_fixed (F : Data M) (y : E.Hom X (V M)) :
    (∃ (U : E.Obj) (s : E.Hom U X) (_ : Epi s) (x : E.Hom U (V M)), act F x = s ≫ₜ y) ↔
      act F y = y := by
  have h := ReplayImage.interpreted F
  unfold ReplayImage.statement at h
  dsimp only at h
  have hy := all_at.mp h (E.bang X) y
  rw [eval, interpBinary, hold_equal] at hy
  have e := iff_of_eq (congrArg Holds hy)
  rw [local_at] at e
  simpa only [eval, interpBinary, hold_equal, Env.cons, Env.pull, ← assoc, comp_bang, act] using e

def operation (M : Model E) (e : E.Hom (V M) (V M)) :
    M.Env [.arr (.atom 0) (.atom 0)] E.one :=
  (M.taut []).cons (E.curry (E.snd E.one (V M) ≫ₜ e))

omit [Topos E] in
theorem operation_apply (M : Model E) (e : E.Hom (V M) (V M)) (x : E.Hom X (V M)) :
    ap (E.bang X ≫ₜ (operation M e).get .z) x = x ≫ₜ e := by
  change ap (E.bang X ≫ₜ E.curry (E.snd E.one (V M) ≫ₜ e)) x = _
  rw [curry_apply, ← assoc, pair_snd]

/-- An ordinary idempotent arrow supplies all the required data. -/
def fromArrow (M : Model E) (e : E.Hom (V M) (V M)) (he : e ≫ₜ e = e) : Data M where
  ops := operation M e
  laws := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · apply all_at.mpr
      intro U s x
      rw [E.terminal s]
      apply (hold_equal _ _).mpr
      let f := E.bang U ≫ₜ (operation M e).get .z
      change ap f (ap f x) = ap f x
      simp only [f, operation_apply, assoc, he]
    · cases h

theorem arrow_image (M : Model E) (e : E.Hom (V M) (V M)) (he : e ≫ₜ e = e)
    (y : E.Hom X (V M)) :
    (∃ (U : E.Obj) (s : E.Hom U X) (_ : Epi s) (x : E.Hom U (V M)), x ≫ₜ e = s ≫ₜ y) ↔
      y ≫ₜ e = y := by
  simpa only [act, fromArrow, operation_apply] using image_fixed (fromArrow M e he) y

end Idempotent

namespace Cancellation
abbrev D (M : Model E) := M.atom 0
abbrev R (M : Model E) := M.atom 1
abbrev Data (M : Model E) := M.TheoryModel ReplayKL.statement.premises

-- The checked operation context is [add, inc, mul, neg, one, zero].
def inc (F : Data M) (d : E.Hom X (D M)) : E.Hom X (R M) :=
  ap (E.bang X ≫ₜ F.ops.get (.s .z)) d

def mul (F : Data M) (r t : E.Hom X (R M)) : E.Hom X (R M) :=
  ap (ap (E.bang X ≫ₜ F.ops.get (.s (.s .z))) r) t

def zero (F : Data M) (X : E.Obj) : E.Hom X (R M) :=
  E.bang X ≫ₜ F.ops.get (.s (.s (.s (.s (.s .z)))))

/-- The premise tests all infinitesimals after *every* base change.
The conclusion holds in the original parameter context. -/
theorem cancel (F : Data M) (b : E.Hom X (R M))
    (ann : ∀ {U} (s : E.Hom U X) (d : E.Hom U (D M)),
        mul F (inc F d) (s ≫ₜ b) = zero F U) : b = zero F X := by
  have h := ReplayKL.interpreted F
  unfold ReplayKL.statement at h
  dsimp only at h
  have hb := all_at.mp h (E.bang X) b
  rw [eval, interpBinary] at hb
  apply (hold_equal _ _).mp
  apply imply_mp hb
  apply all_at.mpr
  intro U s d
  simp only [eval, interpBinary, hold_equal, Env.cons, Env.pull, ← assoc, comp_bang]
  exact ann s d

end Cancellation

#print axioms Idempotent.image_fixed
#print axioms Idempotent.arrow_image
#print axioms Cancellation.cancel
end ToposProof
