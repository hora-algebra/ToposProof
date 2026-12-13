import metatheory.Description
import metatheory.ReplaySplit

/-! Read the two inverse laws in the additive packet at every stage
of an arbitrary topos. No point-generating assumption is made. -/
namespace ToposProof.Splitting
open Base Model
universe u v
variable {E : Base.{u,v}} {V X Y : E.Obj}

abbrev Bin (E : Base) (V : E.Obj) := E.Hom (E.prod V V) V

def binary (m : Bin E V) : E.Hom E.one (E.exp V (E.exp V V)) :=
  E.curry (E.snd E.one V ≫ₜ E.curry m)

def unary (e : E.Hom V V) : E.Hom E.one (E.exp V V) :=
  E.curry (E.snd E.one V ≫ₜ e)

theorem bin_apply (m : Bin E V) (x y : E.Hom X V) :
    ap (ap (E.bang X ≫ₜ binary m) x) y = E.pair x y ≫ₜ m := by
  rw [binary, curry_apply, ← assoc, pair_snd, curry_apply]

theorem un_apply (e : E.Hom V V) (x : E.Hom X V) :
    ap (E.bang X ≫ₜ unary e) x = x ≫ₜ e := by
  rw [unary, curry_apply, ← assoc, pair_snd]

structure Arithmetic (E : Base.{u,v}) (V : E.Obj) where
  sub : Bin E V
  add : Bin E V
  z : E.Hom E.one V
  zero_add : ∀ {X} (x : E.Hom X V), E.pair (E.bang X ≫ₜ z) x ≫ₜ add = x
  sub_self : ∀ {X} (x : E.Hom X V), E.pair x x ≫ₜ sub = E.bang X ≫ₜ z
  sub_add : ∀ {X} (x y : E.Hom X V), E.pair (E.pair x y ≫ₜ sub) y ≫ₜ add = x
  add_sub : ∀ {X} (x y : E.Hom X V), E.pair (E.pair x y ≫ₜ add) y ≫ₜ sub = x

abbrev Preserves (e : E.Hom V V) (m : Bin E V) : Prop :=
  ∀ {X} (x y : E.Hom X V), (E.pair x y ≫ₜ m) ≫ₜ e = E.pair (x ≫ₜ e) (y ≫ₜ e) ≫ₜ m

structure Projection (a : Arithmetic E V) where
  e : E.Hom V V
  add : Preserves e a.add
  sub : Preserves e a.sub
  idem : e ≫ₜ e = e

variable (a : Arithmetic E V)

abbrev line (E : Base) (V : E.Obj) : Model E := ⟨fun _ => V⟩

abbrev opTy := Ty.arr (.atom 0) (.arr (.atom 0) (.atom 0))

def ops : (line E V).Env [opTy, opTy, .atom 0] E.one :=
  (((line E V).taut []).cons (a := .atom 0) a.z).cons
    (a := .arr (.atom 0) (.arr (.atom 0) (.atom 0))) (binary a.add) |>.cons
      (a := .arr (.atom 0) (.arr (.atom 0) (.atom 0))) (binary a.sub)

variable [Topos E]

def model : (line E V).TheoryModel ReplaySplit.statement.premises where
  ops := ops a
  laws := by
    unfold ReplaySplit.statement
    dsimp only
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hs
    · apply all_at.mpr
      intro U s x
      rw [E.terminal s]
      simp only [eval, interpBinary, hold_equal, ops, Env.cons, Env.pull, bin_apply]
      exact a.zero_add x
    rcases List.mem_cons.mp hs with rfl | hs
    · apply all_at.mpr
      intro U s x
      rw [E.terminal s]
      simp only [eval, interpBinary, hold_equal, ops, Env.cons, Env.pull, bin_apply]
      exact a.sub_self x
    rcases List.mem_cons.mp hs with rfl | hs
    · apply all_at.mpr
      intro U s x
      apply all_at.mpr
      intro T t y
      rw [E.terminal s]
      simp only [eval, interpBinary, hold_equal, ops, Env.cons, Env.pull,
        ← assoc, comp_bang, bin_apply]
      exact a.sub_add (t ≫ₜ x) y
    rcases List.mem_cons.mp hs with rfl | hs
    · apply all_at.mpr
      intro U s x
      apply all_at.mpr
      intro T t y
      rw [E.terminal s]
      simp only [eval, interpBinary, hold_equal, ops, Env.cons, Env.pull,
        ← assoc, comp_bang, bin_apply]
      exact a.add_sub (t ≫ₜ x) y
    cases hs

theorem mp_here {M : Model E} {g : Ctx} {ρ : M.Env g X} {p q : Form g}
    (h : Holds (eval (.bin .imp p q) ρ)) (hp : Holds (eval p ρ)) :
    Holds (eval q ρ) := imply_mp h hp

/-- The two inverse laws at all generalized elements. The right summand is
the fixed-point subobject. The image readback identifies it with the image. -/
def Inverse (f : Projection a) : Prop :=
  (∀ {X} (x : E.Hom X V),
    ((E.pair x (x ≫ₜ f.e) ≫ₜ a.sub) ≫ₜ f.e = E.bang X ≫ₜ a.z ∧
      (x ≫ₜ f.e) ≫ₜ f.e = x ≫ₜ f.e) ∧
    E.pair (E.pair x (x ≫ₜ f.e) ≫ₜ a.sub) (x ≫ₜ f.e) ≫ₜ a.add = x) ∧
  (∀ {X} (k w : E.Hom X V), k ≫ₜ f.e = E.bang X ≫ₜ a.z → w ≫ₜ f.e = w →
    E.pair (E.pair k w ≫ₜ a.add) ((E.pair k w ≫ₜ a.add) ≫ₜ f.e) ≫ₜ a.sub = k ∧
      (E.pair k w ≫ₜ a.add) ≫ₜ f.e = w)

theorem inverse (f : Projection a) : Inverse a f := by
  have h := ReplaySplit.interpreted (model a)
  unfold ReplaySplit.statement model at h
  dsimp only at h
  have e := all_here h (unary f.e)
  have p := mp_here e (by
    apply all_at.mpr
    intro Y s x
    apply all_at.mpr
    intro U t y
    rw [E.terminal s]
    simp only [eval, interpBinary, hold_equal, ops, Env.cons, Env.pull,
      ← assoc, comp_bang, bin_apply, un_apply]
    exact f.add (t ≫ₜ x) y)
  have q := mp_here p (by
    apply all_at.mpr
    intro Y s x
    apply all_at.mpr
    intro U t y
    rw [E.terminal s]
    simp only [eval, interpBinary, hold_equal, ops, Env.cons, Env.pull,
      ← assoc, comp_bang, bin_apply, un_apply]
    exact f.sub (t ≫ₜ x) y)
  have r := mp_here q (by
    apply all_at.mpr
    intro U s x
    rw [E.terminal s]
    simp only [eval, interpBinary, hold_equal, Env.cons, Env.pull, un_apply, assoc, f.idem])
  obtain ⟨l, r⟩ := (hold_meet _ _).mp r
  constructor
  · intro U x
    have h' := all_at.mp l (E.bang U) x
    simpa only [eval, interpBinary, hold_equal, hold_meet, ops, Env.cons, Env.pull,
      bin_apply, un_apply] using h'
  · intro U k w hk hw
    have h' := all_here (all_at.mp r (E.bang U) k) w
    have left := mp_here h' (by
      simpa only [eval, interpBinary, hold_equal, ops, Env.cons, Env.pull, un_apply] using hk)
    have right := mp_here left (by
      simpa only [eval, interpBinary, hold_equal, Env.cons, Env.pull, un_apply] using hw)
    simpa only [eval, interpBinary, hold_equal, hold_meet, ops, Env.cons, Env.pull,
      bin_apply, un_apply] using right

#print axioms inverse
end ToposProof.Splitting
