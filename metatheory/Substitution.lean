import Init

namespace ToposProof
inductive Ty where
  | atom : Nat → Ty
  | one | prop
  | prod : Ty → Ty → Ty
  | arr : Ty → Ty → Ty

abbrev Ctx := List Ty
inductive Var : Ctx → Ty → Type where
  | z : Var (a :: g) a
  | s : Var g a → Var (b :: g) a

inductive Null : Ty → Type where
  | unit : Null .one
  | top : Null .prop
  | bot : Null .prop
inductive Unary : Ty → Ty → Type where
  | fst : Unary (.prod a b) a
  | snd : Unary (.prod a b) b
inductive Binary : Ty → Ty → Ty → Type where
  | pair : Binary a b (.prod a b)
  | app : Binary (.arr a b) a b
  | eq : Binary a a .prop
  | conj : Binary .prop .prop .prop
  | disj : Binary .prop .prop .prop
  | imp : Binary .prop .prop .prop
inductive Binder : Ty → Ty → Ty → Type where
  | lam : Binder a b (.arr a b)
  | all : Binder a .prop .prop
  | ex : Binder a .prop .prop

inductive Tm : Ctx → Ty → Type where
  | var : Var g a → Tm g a
  | lit : Null a → Tm g a
  | un : Unary a b → Tm g a → Tm g b
  | bin : Binary a b c → Tm g a → Tm g b → Tm g c
  | bind : Binder a b c → Tm (a :: g) b → Tm g c

variable {g d e : Ctx} {a b : Ty}
abbrev Ren (g d : Ctx) := ∀ {i}, Var g i → Var d i
abbrev Sub (g d : Ctx) := ∀ {i}, Var g i → Tm d i

def up (r : Ren g d) : Ren (b :: g) (b :: d)
  | _, .z => .z
  | _, .s v => .s (r v)

def ren {g d : Ctx} {a : Ty} (r : Ren g d) : Tm g a → Tm d a
  | .var v => .var (r v)
  | .lit k => .lit k
  | .un f x => .un f (ren r x)
  | .bin f x y => .bin f (ren r x) (ren r y)
  | .bind f x => .bind f (ren (up r) x)

def wk (x : Tm g a) : Tm (b :: g) a := ren Var.s x

def liftSub (s : Sub g d) : Sub (b :: g) (b :: d)
  | _, .z => .var .z
  | _, .s v => wk (s v)

def sub {g d : Ctx} {a : Ty} (s : Sub g d) : Tm g a → Tm d a
  | .var v => s v
  | .lit k => .lit k
  | .un f x => .un f (sub s x)
  | .bin f x y => .bin f (sub s x) (sub s y)
  | .bind f x => .bind f (sub (liftSub s) x)

theorem rr (x : Tm g a) (r : Ren g d) (t : Ren d e) (u : Ren g e)
    (h : ∀ {i} (v : Var g i), t (r v) = u v) :
    ren t (ren r x) = ren u x := by
  induction x generalizing d e with
  | var v => simp only [ren, h]
  | lit => rfl
  | un f x ih => exact congrArg (Tm.un f) (ih r t u h)
  | bin f x y ix iy => simp only [ren, ix r t u h, iy r t u h]
  | bind f x ih =>
    apply congrArg (Tm.bind f)
    apply ih (up r) (up t) (up u)
    intro i v
    cases v <;> simp only [up, h]

theorem rs (x : Tm g a) (r : Ren g d) (t : Sub d e) (u : Sub g e)
    (h : ∀ {i} (v : Var g i), t (r v) = u v) :
    sub t (ren r x) = sub u x := by
  induction x generalizing d e with
  | var v => exact h v
  | lit => rfl
  | un f x ih => exact congrArg (Tm.un f) (ih r t u h)
  | bin f x y ix iy => simp only [ren, sub, ix r t u h, iy r t u h]
  | bind f x ih =>
    apply congrArg (Tm.bind f)
    apply ih (up r) (liftSub t) (liftSub u)
    intro i v
    cases v <;> simp only [up, liftSub, h]

theorem sr (x : Tm g a) (r : Sub g d) (t : Ren d e) (u : Sub g e)
    (h : ∀ {i} (v : Var g i), ren t (r v) = u v) :
    ren t (sub r x) = sub u x := by
  induction x generalizing d e with
  | var v => exact h v
  | lit => rfl
  | un f x ih => exact congrArg (Tm.un f) (ih r t u h)
  | bin f x y ix iy => simp only [ren, sub, ix r t u h, iy r t u h]
  | bind f x ih =>
    apply congrArg (Tm.bind f)
    apply ih (liftSub r) (up t) (liftSub u)
    intro i v
    cases v with
    | z => rfl
    | s w =>
      simp only [liftSub, wk, ← h w]
      exact (rr (r w) Var.s (up t) (fun v => .s (t v)) (by intros; rfl)).trans
        (rr (r w) t Var.s (fun v => .s (t v)) (by intros; rfl)).symm

theorem weakening (x : Tm g a) (t : Sub g d) :
    sub (liftSub t) (wk (b := b) x) = wk (sub t x) :=
  (rs x Var.s (liftSub t) (fun v => wk (t v)) (by intros; rfl)).trans
    (sr x t Var.s (fun v => wk (t v)) (by intros; rfl)).symm

theorem substitution (x : Tm g a) (r : Sub g d) (t : Sub d e) (u : Sub g e)
    (h : ∀ {i} (v : Var g i), sub t (r v) = u v) :
    sub t (sub r x) = sub u x := by
  induction x generalizing d e with
  | var v => exact h v
  | lit => rfl
  | un f x ih => exact congrArg (Tm.un f) (ih r t u h)
  | bin f x y ix iy => simp only [sub, ix r t u h, iy r t u h]
  | bind f x ih =>
    apply congrArg (Tm.bind f)
    apply ih (liftSub r) (liftSub t) (liftSub u)
    intro i v
    cases v <;> simp only [liftSub, sub, weakening, h]

def single (x : Tm g a) : Sub (a :: g) g
  | _, .z => x
  | _, .s v => .var v

-- Substitute the outer y for x inside λy. λz. x.
theorem capture (a : Ty) :
    sub (single (g := [a]) (a := a) (.var .z))
      (.bind (.lam (a := a)) (.bind (.lam (a := a)) (.var (.s (.s .z))))) =
      .bind .lam (.bind .lam (.var (.s (.s .z)))) := by rfl

#print axioms weakening
#print axioms substitution
#print axioms capture
end ToposProof
