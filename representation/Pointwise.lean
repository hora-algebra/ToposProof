import representation.Interpretation
import metatheory.PresheafLogic

/-! Truth at a stage of a presheaf topos. A formula whose parameters are
elements over an object `i` is tested on the representable at `i`. Universal
quantifiers and implications look along every arrow into `i`. An existential
quantifier has a witness over `i` itself, since the identity already covers. -/
namespace ToposProof.Presheaf
open Base Model
universe u
variable {C : Small.{u}} {i j k : C.Obj} {A B D : Presheaf C}
  {M : Model (category C)} {g : Ctx} {a b : Ty}

theorem element_pull (u : C.Hom j i) (x : A.obj i) :
    comp (element (A := rep i) u) (element x) = element (A.res u x) :=
  Map.ext fun _ v => A.compose v u x

theorem element_map (f : Map A B) (x : A.obj i) : comp (element x) f = element (f.app x) :=
  Map.ext fun _ v => f.natural v x

theorem element_injective {x y : A.obj i} (h : element x = element y) : x = y := by
  have e := congrArg (fun f : Map (rep i) A => f.app (C.id i)) h
  change A.res (C.id i) x = A.res (C.id i) y at e
  simpa only [identity] using e

theorem element_surjective (f : Map (rep i) A) : ∃ x, f = element x :=
  ⟨_, (yoneda f).symm⟩

/-- Application of a coherent family to an element uses its component at the identity. -/
theorem ap_element (f : (expo A B).obj i) (x : A.obj i) :
    ap (E := category C) (X := rep i) (A := A) (B := B) (element f) (element x) =
      element (f.run (C.id i) x) := by
  apply Map.ext
  intro j u
  change C.Hom j i at u
  change f.run (C.comp (C.id j) u) (A.res u x) = B.res u (f.run (C.id i) x)
  rw [f.natural, C.id_comp, C.comp_id]

/-- Parameters over `i`, one element for each variable. -/
structure At (M : Model (category C)) (g : Ctx) (i : C.Obj) where
  get : ∀ {a}, Var g a → (M.obj a : Presheaf C).obj i

namespace At

def cons (ρ : At M g i) (x : (M.obj a : Presheaf C).obj i) : At M (a :: g) i where
  get
    | .z => x
    | .s v => ρ.get v

def res (u : C.Hom j i) (ρ : At M g i) : At M g j where
  get v := (M.obj _ : Presheaf C).res u (ρ.get v)

def env (ρ : At M g i) : M.Env g (rep i) := ⟨fun v => element (ρ.get v)⟩

/-- Restrict global parameters to a stage. -/
def of (ρ : M.Env g (category C).one) (i : C.Obj) : At M g i :=
  ⟨fun v => (ρ.get v).app (i := i) PUnit.unit⟩

theorem env_cons (ρ : At M g i) (x : (M.obj a : Presheaf C).obj i) :
    (ρ.cons x).env = ρ.env.cons (a := a) (element x) := by
  apply Env.ext
  intro _ v
  cases v <;> rfl

theorem env_res (u : C.Hom j i) (ρ : At M g i) :
    (ρ.res u).env = ρ.env.pull (element (A := rep i) u) :=
  Env.ext fun _ => (element_pull u _).symm

theorem ext {ρ τ : At M g i} (h : ∀ {a} (v : Var g a), ρ.get v = τ.get v) : ρ = τ := by
  cases ρ
  cases τ
  congr
  funext a v
  exact h v

theorem res_cons (u : C.Hom j i) (ρ : At M g i) (x : (M.obj a : Presheaf C).obj i) :
    (ρ.cons x).res u = (ρ.res u).cons ((M.obj a : Presheaf C).res u x) := by
  apply ext
  intro _ v
  cases v <;> rfl

theorem res_comp (v : C.Hom k j) (u : C.Hom j i) (ρ : At M g i) :
    (ρ.res u).res v = ρ.res (C.comp v u) :=
  ext fun w => ((M.obj _ : Presheaf C).compose v u (ρ.get w)).symm

theorem res_id (ρ : At M g i) : ρ.res (C.id i) = ρ :=
  ext fun w => (M.obj _ : Presheaf C).identity _ (ρ.get w)

theorem env_of (ρ : M.Env g (category C).one) (i : C.Obj) :
    (of ρ i).env = ρ.pull ((category C).bang (rep i)) :=
  Env.ext fun _ => Map.ext fun _ _ => ((ρ.get _).natural _ PUnit.unit).symm

theorem of_res (ρ : M.Env g (category C).one) (u : C.Hom j i) : (of ρ i).res u = of ρ j :=
  ext fun v => ((ρ.get v).natural u PUnit.unit).symm

end At

/-- The value of a term at a stage. -/
def value (t : Tm g a) (ρ : At M g i) : (M.obj a : Presheaf C).obj i :=
  (show Map (rep i) (M.obj a) from eval t ρ.env).app (C.id i)

theorem eval_value (t : Tm g a) (ρ : At M g i) : eval t ρ.env = element (value t ρ) :=
  (yoneda _).symm

theorem value_res (t : Tm g a) (u : C.Hom j i) (ρ : At M g i) :
    value t (ρ.res u) = (M.obj a : Presheaf C).res u (value t ρ) := by
  apply element_injective
  rw [← eval_value, At.env_res, ← reindex, eval_value, ← element_pull]

theorem value_of (t : Tm g a) (ρ : M.Env g (category C).one) (i : C.Obj) :
    value t (At.of ρ i) = (show Map (const C PUnit) (M.obj a) from eval t ρ).app PUnit.unit := by
  rw [value, At.env_of, ← reindex]
  rfl

/-- The formula holds at stage `i`. -/
def Forced (p : Form g) (ρ : At M g i) : Prop := Holds (eval p ρ.env)

theorem forced_res {p : Form g} {ρ : At M g i} (h : Forced p ρ) (u : C.Hom j i) :
    Forced p (ρ.res u) := by
  rw [Forced, At.env_res, ← reindex]
  exact Base.pull h _

/-- A closed statement is valid exactly when it holds at every stage. -/
theorem holds_forced (p : Form g) (ρ : M.Env g (category C).one) :
    Holds (eval p ρ) ↔ ∀ i, Forced p (At.of ρ i) := by
  constructor
  · intro h i
    rw [Forced, At.env_of, ← reindex]
    exact Base.pull h _
  · intro h
    apply (holds_iff _).mpr
    rintro i ⟨⟩
    apply (element_holds _ _).mp
    have e := h i
    rw [Forced, At.env_of, ← reindex] at e
    have same : (element (A := const C PUnit) (i := i) PUnit.unit) =
        (category C).bang (rep i) := Map.ext fun _ _ => rfl
    rw [same]
    exact e

theorem forced_and (p q : Form g) (ρ : At M g i) :
    Forced (.bin .conj p q) ρ ↔ Forced p ρ ∧ Forced q ρ := hold_meet _ _

theorem forced_or (p q : Form g) (ρ : At M g i) :
    Forced (.bin .disj p q) ρ ↔ Forced p ρ ∨ Forced q ρ := join_representable _ _

theorem forced_eq (s t : Tm g a) (ρ : At M g i) :
    Forced (.bin .eq s t) ρ ↔ value s ρ = value t ρ := by
  rw [Forced, eval, interpBinary, hold_equal, eval_value, eval_value]
  exact ⟨element_injective, congrArg _⟩

theorem forced_imp (p q : Form g) (ρ : At M g i) :
    Forced (.bin .imp p q) ρ ↔ ∀ j (u : C.Hom j i), Forced p (ρ.res u) → Forced q (ρ.res u) := by
  constructor
  · intro h j u hp
    rw [Forced, At.env_res, ← reindex] at hp ⊢
    exact (hold_imply _ _).mp h _ hp
  · intro h
    apply (imply_pointwise _ _).mpr
    intro j u hp
    change C.Hom j i at u
    have hp' := (element_holds (A := rep i) _ u).mpr hp
    apply (element_holds (A := rep i) _ u).mp
    have e := h j u (by rw [Forced, At.env_res, ← reindex]; exact hp')
    rw [Forced, At.env_res, ← reindex] at e
    exact e

theorem forced_all (p : Form (a :: g)) (ρ : At M g i) :
    Forced (.bind .all p) ρ ↔
      ∀ j (u : C.Hom j i) (x : (M.obj a : Presheaf C).obj j), Forced p ((ρ.res u).cons x) := by
  constructor
  · intro h j u x
    rw [Forced, At.env_cons, At.env_res]
    exact all_at.mp h _ _
  · intro h
    apply all_at.mpr
    intro U s x
    change Map U (rep i) at s
    change Map U (M.obj a) at x
    apply (holds_iff _).mpr
    intro j y
    apply (element_holds _ y).mp
    change Holds ((category C).comp (element y) (eval p _))
    rw [reindex]
    let u : C.Hom j i := s.app y
    have e := h j u (x.app y)
    rw [Forced, At.env_cons, At.env_res] at e
    have same : ((ρ.env.pull s).cons (a := a) x).pull (element y) =
        (ρ.env.pull (element (A := rep i) u)).cons (a := a) (element (x.app y)) := by
      apply Env.ext
      intro _ v
      cases v with
      | z => exact element_map x y
      | s v => exact Map.ext fun _ w => congrArg (element (ρ.get v)).app (s.natural w y)
    rw [same]
    exact e

/-- The arrows after which a witness can be found. -/
def witnesses (p : Form (a :: g)) (ρ : At M g i) : Sieve i where
  mem {j} u := ∃ x : (M.obj a : Presheaf C).obj j, Forced p ((ρ.res u).cons x)
  down := by
    rintro j k u v ⟨x, hx⟩
    refine ⟨(M.obj a : Presheaf C).res v x, ?_⟩
    have e := forced_res hx v
    rwa [At.res_cons, At.res_comp] at e

theorem witnesses_res (p : Form (a :: g)) (ρ : At M g i) (u : C.Hom j i) :
    witnesses p (ρ.res u) = restrictSieve u (witnesses p ρ) := by
  apply Sieve.ext
  intro k v
  change (∃ x, Forced p (((ρ.res u).res v).cons x)) ↔ ∃ x, Forced p ((ρ.res (C.comp v u)).cons x)
  rw [At.res_comp]

theorem forced_ex (p : Form (a :: g)) (ρ : At M g i) :
    Forced (.bind .ex p) ρ ↔ ∃ x : (M.obj a : Presheaf C).obj i, Forced p (ρ.cons x) := by
  constructor
  · intro h
    -- The stages with a witness form a sieve, compared with the join of all witnesses.
    let q : Predicate (rep i) := {
      app := fun {j} u => witnesses p (ρ.res (show C.Hom j i from u))
      natural := fun {j k} u v => by
        change witnesses p (ρ.res (C.comp u (show C.Hom k i from v))) =
          restrictSieve u (witnesses p (ρ.res (show C.Hom k i from v)))
        rw [← At.res_comp]
        exact witnesses_res _ _ _ }
    have hq : TrueEverywhere q := by
      apply exists_elim h
      apply (hold_imply _ _).mpr
      intro U s hs
      apply (holds_iff _).mpr
      intro j y
      change Map U (prod (rep i) (M.obj a)) at s
      have e := Base.pull hs (element y)
      let u : C.Hom j i := (s.app y).1
      let x : (M.obj a : Presheaf C).obj j := (s.app y).2
      change ∃ x, Forced p (((ρ.res u).res (C.id j)).cons x)
      refine ⟨x, ?_⟩
      rw [At.res_id, Forced, At.env_cons, At.env_res]
      rw [reindex, reindex] at e
      have same : ((ρ.env.up a).pull s).pull (element y) =
          (ρ.env.pull (element (A := rep i) u)).cons (a := a) (element x) := by
        apply Env.ext
        intro _ v
        cases v with
        | z => exact Map.ext fun _ w => congrArg Prod.snd (s.natural w y)
        | s v =>
          exact Map.ext fun _ w =>
            congrArg (fun z => (element (ρ.get v)).app (Prod.fst z)) (s.natural w y)
      rw [same] at e
      exact e
    obtain ⟨x, hx⟩ := (holds_iff _).mp hq i (C.id i)
    refine ⟨x, ?_⟩
    change Forced p (((ρ.res (C.id i)).res (C.id i)).cons x) at hx
    rwa [At.res_id, At.res_id] at hx
  · rintro ⟨x, hx⟩
    rw [Forced, At.env_cons] at hx
    exact exists_here _ hx

theorem forced_top (ρ : At M g i) : Forced (.lit .top) ρ := rfl

theorem forced_bot (ρ : At M g i) : ¬ Forced (.lit .bot) ρ := by
  intro h
  exact (holds_iff _).mp (bottom_elim h (never (rep i))) i (C.id i)

/-! Values of the term constructors. -/

theorem value_var (v : Var g a) (ρ : At M g i) : value (.var v) ρ = ρ.get v :=
  (M.obj a : Presheaf C).identity _ _

theorem value_unit (ρ : At M g i) : value (.lit .unit) ρ = PUnit.unit := rfl

theorem value_fst (t : Tm g (.prod a b)) (ρ : At M g i) :
    value (.un .fst t) ρ = (value t ρ).1 := rfl

theorem value_snd (t : Tm g (.prod a b)) (ρ : At M g i) :
    value (.un .snd t) ρ = (value t ρ).2 := rfl

theorem value_pair (s : Tm g a) (t : Tm g b) (ρ : At M g i) :
    value (.bin .pair s t) ρ = (value s ρ, value t ρ) := rfl

theorem value_app (f : Tm g (.arr a b)) (x : Tm g a) (ρ : At M g i) :
    value (.bin .app f x) ρ = (value f ρ).run (C.id i) (value x ρ) := by
  apply element_injective
  rw [← eval_value, eval, interpBinary, eval_value, eval_value]
  exact ap_element _ _

theorem value_wk (t : Tm g a) (ρ : At M g i) (x : (M.obj b : Presheaf C).obj i) :
    value (wk t) (ρ.cons x) = value t ρ := by
  apply element_injective
  rw [← eval_value, ← eval_value, At.env_cons, eval_wk_cons]

theorem forced_wk (p : Form g) (ρ : At M g i) (x : (M.obj b : Presheaf C).obj i) :
    Forced (wk p) (ρ.cons x) ↔ Forced p ρ := by
  rw [Forced, Forced, At.env_cons, eval_wk_cons]

#print axioms holds_forced
#print axioms forced_all
#print axioms forced_ex
#print axioms value_app
end ToposProof.Presheaf
