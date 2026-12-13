import metatheory.Substitution
import metatheory.Existence

/-! Interpretation of the internal language at arbitrary generalized elements. -/
namespace ToposProof
open Base
universe u v
variable {E : Base.{u,v}}

/-- The pure language has atomic sorts. Theory operations are added in context. -/
structure Model (E : Base.{u,v}) where
  atom : Nat → E.Obj

namespace Model
variable (M : Model E)

@[reducible] def obj : Ty → E.Obj
  | .atom i => M.atom i
  | .one => E.one
  | .prop => E.Ω
  | .prod a b => E.prod (obj a) (obj b)
  | .arr a b => E.exp (obj a) (obj b)

@[reducible] def context : Ctx → E.Obj
  | [] => E.one
  | a :: g => E.prod (context g) (M.obj a)

structure Env (g : Ctx) (X : E.Obj) where
  get : ∀ {a}, Var g a → E.Hom X (M.obj a)

variable {M} {g d : Ctx} {a b : Ty} {X Y Z : E.Obj}

namespace Env

theorem ext {ρ τ : M.Env g X} (h : ∀ {i} (j : Var g i), ρ.get j = τ.get j) :
    ρ = τ := by
  cases ρ
  cases τ
  congr
  funext i j
  exact h j

def pull (ρ : M.Env g X) (s : E.Hom Y X) : M.Env g Y :=
  ⟨fun v => s ≫ₜ ρ.get v⟩

def cons (ρ : M.Env g X) (x : E.Hom X (M.obj a)) : M.Env (a :: g) X where
  get
    | .z => x
    | .s v => ρ.get v

def up (ρ : M.Env g X) (a : Ty) : M.Env (a :: g) (E.prod X (M.obj a)) :=
  (ρ.pull (E.fst X _)).cons (E.snd X _)

@[simp] theorem pull_id (ρ : M.Env g X) : ρ.pull (E.ident X) = ρ := by
  apply ext
  intro i j
  exact E.id_comp _

theorem pull_pull (ρ : M.Env g X) (s : E.Hom Y X) (t : E.Hom Z Y) :
    (ρ.pull s).pull t = ρ.pull (t ≫ₜ s) := by
  apply ext
  intro i j
  exact (E.assoc _ _ _).symm

theorem up_pair (ρ : M.Env g X) (s : E.Hom Y X) (x : E.Hom Y (M.obj a)) :
    (ρ.up a).pull (E.pair s x) = (ρ.pull s).cons x := by
  apply ext
  intro i j
  cases j <;> simp only [up, cons, pull, pair_snd, ← assoc, pair_fst]

theorem up_lift (ρ : M.Env g X) (s : E.Hom Y X) (a : Ty) :
    (ρ.up a).pull (lift s (M.obj a)) = (ρ.pull s).up a := by
  rw [lift, up_pair, up, pull_pull]

end Env

def taut (M : Model E) : (g : Ctx) → M.Env g (M.context g)
  | [] => ⟨fun v => nomatch v⟩
  | a :: g => (M.taut g).up a

def Env.tuple {g : Ctx} (ρ : M.Env g X) : E.Hom X (M.context g) :=
  match g with
  | [] => E.bang X
  | _ :: _ => E.pair (Env.tuple ⟨fun v => ρ.get (.s v)⟩) (ρ.get .z)

theorem Env.taut_tuple (ρ : M.Env g X) : (M.taut g).pull ρ.tuple = ρ := by
  induction g with
  | nil =>
    apply Env.ext
    intro i j
    cases j
  | cons a g ih =>
    rw [taut, Env.tuple, Env.up_pair, ih]
    apply Env.ext
    intro i j
    cases j <;> rfl

variable [Topos E]

def interpNull (M : Model E) (X : E.Obj) : Null a → E.Hom X (M.obj a)
  | .unit => E.bang X
  | .top => E.trueAt X
  | .bot => E.bottom X

def interpUnary (M : Model E) : Unary a b → E.Hom X (M.obj a) → E.Hom X (M.obj b)
  | .fst, x => x ≫ₜ E.fst _ _
  | .snd, x => x ≫ₜ E.snd _ _

def interpBinary (M : Model E) {c : Ty} :
    Binary a b c → E.Hom X (M.obj a) → E.Hom X (M.obj b) → E.Hom X (M.obj c)
  | .pair, x, y => E.pair x y
  | .app, x, y => ap x y
  | .eq, x, y => equal x y
  | .conj, x, y => meet x y
  | .disj, x, y => join x y
  | .imp, x, y => imply x y

def interpBind (M : Model E) {c : Ty} :
    Binder a b c → E.Hom (E.prod X (M.obj a)) (M.obj b) → E.Hom X (M.obj c)
  | .lam, f => E.curry f
  | .all, f => every f
  | .ex, f => existsP f

def eval {g : Ctx} {a : Ty} {X : E.Obj} (t : Tm g a) (ρ : M.Env g X) :
    E.Hom X (M.obj a) :=
  match t with
  | .var v => ρ.get v
  | .lit k => M.interpNull X k
  | .un f t => M.interpUnary f (eval t ρ)
  | .bin f t u => M.interpBinary f (eval t ρ) (eval u ρ)
  | .bind f t => M.interpBind f (eval t (ρ.up _))

theorem reindex (t : Tm g a) (ρ : M.Env g X) (s : E.Hom Y X) :
    s ≫ₜ eval t ρ = eval t (ρ.pull s) := by
  induction t generalizing X Y with
  | var => rfl
  | lit k =>
    cases k
    · exact comp_bang _
    · exact comp_true _
    · exact E.bottom_pull s
  | un f x ih =>
    cases f <;> simp only [eval, interpUnary, ← assoc, ih]
  | bin f x y ix iy =>
    cases f <;>
      simp only [eval, interpBinary, comp_pair, ap_pull, equal_pull, meet_pull, join_pull, imply_pull, ix, iy]
  | bind f x ih =>
    cases f <;> simp only [eval, interpBind, curry_pull, every_pull, exists_pull, ih, Env.up_lift]

def Env.renamed (ρ : M.Env d X) (r : Ren g d) : M.Env g X := ⟨fun j => ρ.get (r j)⟩

omit [Topos E] in
theorem Env.rename_up (ρ : M.Env d X) (r : Ren g d) (a : Ty) :
    (ρ.up a).renamed (ToposProof.up r) = (ρ.renamed r).up a := by
  apply Env.ext
  intro i j
  cases j <;> rfl

theorem eval_ren (t : Tm g a) (r : Ren g d) (ρ : M.Env d X) :
    eval (ren r t) ρ = eval t (ρ.renamed r) := by
  induction t generalizing d X with
  | var | lit => rfl
  | un f x ih => simp only [ren, eval, ih]
  | bin f x y ix iy => simp only [ren, eval, ix, iy]
  | bind f x ih => simp only [ren, eval, ih, Env.rename_up]

theorem eval_wk (t : Tm g a) (ρ : M.Env g X) (b : Ty) :
    eval (wk t) (ρ.up b) = E.fst X (M.obj b) ≫ₜ eval t ρ := by
  rw [wk, eval_ren, reindex]
  rfl

theorem eval_wk_cons (t : Tm g a) (ρ : M.Env g X) (x : E.Hom X (M.obj b)) :
    eval (wk t) (ρ.cons x) = eval t ρ := by
  rw [wk, eval_ren]
  rfl

def Env.substituted (ρ : M.Env d X) (σ : Sub g d) : M.Env g X :=
  ⟨fun j => eval (σ j) ρ⟩

theorem Env.sub_up (ρ : M.Env d X) (σ : Sub g d) (a : Ty) :
    (ρ.up a).substituted (liftSub σ) = (ρ.substituted σ).up a := by
  apply Env.ext
  intro i j
  cases j with
  | z => rfl
  | s k => exact eval_wk (σ k) ρ a

theorem eval_sub (t : Tm g a) (σ : Sub g d) (ρ : M.Env d X) :
    eval (sub σ t) ρ = eval t (ρ.substituted σ) := by
  induction t generalizing d X with
  | var | lit => rfl
  | un f x ih => simp only [sub, eval, ih]
  | bin f x y ix iy => simp only [sub, eval, ix, iy]
  | bind f x ih => simp only [sub, eval, ih, Env.sub_up]

theorem eval_single (t : Tm (b :: g) a) (x : Tm g b) (ρ : M.Env g X) :
    eval (sub (single x) t) ρ = eval t (ρ.cons (eval x ρ)) := by
  rw [eval_sub]
  congr 1
  apply Env.ext
  intro i j
  cases j <;> rfl

theorem eval_pair (t : Tm (b :: g) a) (ρ : M.Env g X) (s : E.Hom Y X)
    (x : E.Hom Y (M.obj b)) :
    E.pair s x ≫ₜ eval t (ρ.up b) = eval t ((ρ.pull s).cons x) := by
  rw [reindex, Env.up_pair]

theorem eval_instance (t : Tm (b :: g) a) (x : Tm g b) (ρ : M.Env g X) :
    E.pair (E.ident X) (eval x ρ) ≫ₜ eval t (ρ.up b) = eval (sub (single x) t) ρ := by
  rw [eval_pair, Env.pull_id, eval_single]

def denote (M : Model E) (t : Tm g a) : E.Hom (M.context g) (M.obj a) := eval t (M.taut g)

def substitutionMap (M : Model E) (σ : Sub g d) : E.Hom (M.context d) (M.context g) :=
  ((M.taut d).substituted σ).tuple

theorem eval_denote (t : Tm g a) (ρ : M.Env g X) :
    ρ.tuple ≫ₜ M.denote t = eval t ρ := by
  rw [denote, reindex, Env.taut_tuple]

theorem denote_sub (M : Model E) (t : Tm g a) (σ : Sub g d) :
    M.denote (sub σ t) = M.substitutionMap σ ≫ₜ M.denote t := by
  rw [substitutionMap, eval_denote, denote, eval_sub]

omit [Topos E] in
theorem Env.tuple_pull (ρ : M.Env g X) (s : E.Hom Y X) :
    (ρ.pull s).tuple = s ≫ₜ ρ.tuple := by
  induction g with
  | nil => rw [tuple, tuple, comp_bang]
  | cons a g ih =>
    rw [tuple, tuple, comp_pair, ← ih]
    rfl

omit [Topos E] in
theorem tuple_taut (M : Model E) (g : Ctx) : (M.taut g).tuple = E.ident (M.context g) := by
  induction g with
  | nil => exact (E.terminal _).symm
  | cons a g ih =>
    rw [taut, Env.tuple]
    change E.pair ((M.taut g).pull (E.fst _ (M.obj a))).tuple (E.snd _ _) = _
    rw [Env.tuple_pull, ih, comp_id, pair_proj]

theorem substitution_id (M : Model E) (g : Ctx) :
    M.substitutionMap (g := g) Tm.var = E.ident (M.context g) := by
  exact M.tuple_taut g

theorem substitution_comp (M : Model E) {e : Ctx} (σ : Sub g d) (τ : Sub d e) :
    M.substitutionMap (fun i => sub τ (σ i)) =
      M.substitutionMap τ ≫ₜ M.substitutionMap σ := by
  unfold substitutionMap
  rw [← Env.tuple_pull]
  congr 1
  apply Env.ext
  intro i j
  exact (eval_sub (σ j) τ (M.taut e)).trans (eval_denote (σ j) _).symm

#print axioms reindex
#print axioms denote_sub
#print axioms substitution_comp
end Model
end ToposProof
