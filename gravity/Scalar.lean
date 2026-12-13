import gravity.Line
import gravity.ScalarSyntax

/-! The twelve interpreted axioms from developments.sdg.sdg().
Use a whole change of sheaf parameters in the injectivity half of KL. -/
namespace ToposProof.Gravity.Scalar
open GR.Synthetic GR.Synthetic.Formal Base Model
noncomputable section

abbrev model : Model E := ⟨fun n => if n = 0 then delta else line⟩
abbrev r := Ty.atom 1
abbrev d := Ty.atom 0
abbrev bin := Ty.arr r (.arr r r)

def ops : model.Env ctx E.one :=
  (model.taut []).cons (a := r) zero
  |>.cons (a := r) unit
  |>.cons (a := .arr r r) (named negate)
  |>.cons (a := bin) (named₂ times)
  |>.cons (a := .arr d r) (named inc)
  |>.cons (a := bin) (named₂ plus)

abbrev Law (p : Form ctx) := Holds (eval p ops)

theorem affine_unique {X : Sheaf} (p q : Hom X lines)
    (h : ∀ A (x : X.space.obj A) (v : Delta.obj A),
      (p.app x).1 + inc.app v * (p.app x).2 =
      (q.app x).1 + inc.app v * (q.app x).2) : p = q := by
  apply Morph.ext
  intro A x
  apply (Formal.KL.component A).symm.injective
  apply Family.ext
  intro B u v
  change (affine.app (p.app x)).app u v = (affine.app (q.app x)).app u v
  rw [affine_formula, affine_formula]
  have e := h B (X.space.map u x) v
  rw [← p.natural, ← q.natural] at e
  exact e

theorem kl_valid : Law law_KL := by
  apply (hold_meet _ _).mpr
  constructor
  · apply all_at.mpr
    intro X s f
    obtain ⟨p, hp, _⟩ := kl_in_context (X := X) f
    apply exists_here (a := r) (M := model) (E.comp p (E.fst line line))
    apply exists_here (a := r) (M := model) (E.comp p (E.snd line line))
    apply all_at.mpr
    intro U u v
    apply (hold_equal _ _).mpr
    apply Morph.ext
    intro A x
    have e := congrArg (fun a : Hom X paths =>
      (a.app (u.app x)).app (Arrow.id A) (v.app x)) hp
    exact e.symm.trans (affine_formula _ _ _)
  · apply all_at.mpr
    intro U s a
    apply all_at.mpr
    intro V t b
    apply all_at.mpr
    intro W u c
    apply all_at.mpr
    intro Z w e
    apply imp_at.mpr
    intro Y y h
    let p : Hom Y lines := E.pair ((((y ≫ₜ w) ≫ₜ u) ≫ₜ t) ≫ₜ a) (((y ≫ₜ w) ≫ₜ u) ≫ₜ b)
    let q : Hom Y lines := E.pair ((y ≫ₜ w) ≫ₜ c) (y ≫ₜ e)
    have same : p = q := by
      apply affine_unique
      intro A x v
      have atD := (hold_equal _ _).mp ((hold_every _).mp h)
      exact congrArg (fun g : Hom (pairSheaf Y delta) line => g.app (A := A) (x,v)) atD
    apply (hold_meet _ _).mpr
    exact ⟨(hold_equal _ _).mpr (congrArg (fun g => E.comp g (E.fst line line)) same),
      (hold_equal _ _).mpr (congrArg (fun g => E.comp g (E.snd line line)) same)⟩

theorem covers_valid : Law law_covers := by
  apply all_at.mpr
  intro U s x
  apply imp_at.mpr
  intro V u h
  let y : Hom V line := u ≫ₜ x
  have sq (A) (v : V.space.obj A) : y.app v * y.app v = 0 :=
    congrArg (fun g : Hom V line => g.app v) ((hold_equal _ _).mp h)
  apply exists_here (factorD y sq)
  exact (hold_equal _ _).mpr rfl

theorem monic_valid : Law law_monic := by
  apply all_at.mpr
  intro U s x
  apply all_at.mpr
  intro V t y
  apply imp_at.mpr
  intro W u h
  apply (hold_equal _ _).mpr
  exact inc_mono _ _ ((hold_equal _ _).mp h)

theorem square_valid : Law law_square_zero := by
  apply all_at.mpr
  intro U s v
  exact (hold_equal _ _).mpr (Morph.ext (fun _ x => square (v.app x)))

theorem add_assoc_valid : Law law_add_assoc := by
  unfold Law law_add_assoc
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨⟨⟨_,x⟩,y⟩,z⟩
  change R.obj A at x y z
  exact add_assoc x y z

theorem add_comm_valid : Law law_add_comm := by
  unfold Law law_add_comm
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨⟨_,x⟩,y⟩
  change R.obj A at x y
  exact add_comm x y

theorem add_neg_valid : Law law_add_neg := by
  unfold Law law_add_neg
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  change R.obj A at x
  exact neg_add_cancel x

theorem add_zero_valid : Law law_add_zero := by
  unfold Law law_add_zero
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  change R.obj A at x
  exact zero_add x

theorem dist_valid : Law law_dist := by
  unfold Law law_dist
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨⟨⟨_,x⟩,y⟩,z⟩
  change R.obj A at x y z
  exact mul_add x y z

theorem mul_assoc_valid : Law law_mul_assoc := by
  unfold Law law_mul_assoc
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨⟨⟨_,x⟩,y⟩,z⟩
  change R.obj A at x y z
  exact mul_assoc x y z

theorem mul_comm_valid : Law law_mul_comm := by
  unfold Law law_mul_comm
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨⟨_,x⟩,y⟩
  change R.obj A at x y
  exact mul_comm x y

theorem mul_one_valid : Law law_mul_one := by
  unfold Law law_mul_one
  simp only [eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,x⟩
  change R.obj A at x
  exact one_mul x

theorem all_valid : Satisfies ops laws := by
  intro p h
  rcases List.mem_cons.mp h with rfl | h
  · exact kl_valid
  rcases List.mem_cons.mp h with rfl | h
  · exact add_assoc_valid
  rcases List.mem_cons.mp h with rfl | h
  · exact add_comm_valid
  rcases List.mem_cons.mp h with rfl | h
  · exact add_neg_valid
  rcases List.mem_cons.mp h with rfl | h
  · exact add_zero_valid
  rcases List.mem_cons.mp h with rfl | h
  · exact covers_valid
  rcases List.mem_cons.mp h with rfl | h
  · exact dist_valid
  rcases List.mem_cons.mp h with rfl | h
  · exact monic_valid
  rcases List.mem_cons.mp h with rfl | h
  · exact mul_assoc_valid
  rcases List.mem_cons.mp h with rfl | h
  · exact mul_comm_valid
  rcases List.mem_cons.mp h with rfl | h
  · exact mul_one_valid
  rcases List.mem_cons.mp h with rfl | h
  · exact square_valid
  cases h

def smooth : model.TheoryModel laws := ⟨ops, all_valid⟩

/-- The exact premises of the checked KL cancellation packet. -/
def replay : Cancellation.Data model where
  ops := ops
  laws := by
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact dist_valid
    rcases List.mem_cons.mp h with rfl | h
    · exact add_zero_valid
    rcases List.mem_cons.mp h with rfl | h
    · exact add_neg_valid
    rcases List.mem_cons.mp h with rfl | h
    · exact add_assoc_valid
    rcases List.mem_cons.mp h with rfl | h
    · exact kl_valid
    cases h

theorem cancel {X : Sheaf} (b : Hom X line)
    (ann : ∀ {U : Sheaf} (s : Hom U X) (v : Hom U delta),
      times.comp (E.pair (inc.comp v) (b.comp s)) = zero.comp (E.bang U)) :
    b = zero.comp (E.bang X) :=
  Cancellation.cancel (X := X) replay b ann

#print axioms kl_valid
#print axioms all_valid
#print axioms cancel
end
end ToposProof.Gravity.Scalar
