import representation.CodeFamily

/-! The meaning of the finiteness formula. Validity of `finiteType n` says
that over every stage some list of `n` codes meets every class of primitive
codes, also after restriction. When the family of codes is finite and
complete the codes disappear from this condition. -/
namespace ToposProof.Representations
open CategoryTheory Presheaf Base Model
noncomputable section
variable {K : Type} [Field K] {C : Small.{0}} {i j : C.Obj}

/-- Restriction along the identity of a stage changes nothing up to isomorphism. -/
def pullPostId (A : Linear K (slice C i)) : A.pull (post (C.id i)) ≅ A :=
  Linear.pullIso (F := post (C.id i))
    (G := ⟨fun x => x, fun u => u, fun _ => rfl, fun _ _ => rfl⟩) {
      go := fun _ => ⟨C.id _, (C.id_comp _).trans (C.comp_id _).symm⟩
      back := fun _ => ⟨C.id _, (C.id_comp _).trans (C.comp_id _)⟩
      go_back := fun _ => Subtype.ext (C.id_comp _)
      back_go := fun _ => Subtype.ext (C.id_comp _)
      natural := fun _ => Subtype.ext ((C.comp_id _).trans (C.id_comp _).symm) } A

theorem forced_value {M : Model (category C)} {g : Ctx} (p : Form g) (ρ : At M g i) :
    Forced p ρ ↔ (show Sieve i from value p ρ).mem (C.id i) := by
  rw [Forced, eval_value]
  exact element_holds (ident (truthValues C)) (show Sieve i from value p ρ)

namespace CodeFamily
variable (F : CodeFamily K C)

/-- The entries of a tuple of codes. -/
def entries : (n : ℕ) → (F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).obj i →
    Fin n → F.codes.obj i
  | 0, _ => Fin.elim0
  | n + 1, c => Fin.snoc (α := fun _ => F.codes.obj i) (entries n c.1) c.2

def tuple : (n : ℕ) → (Fin n → F.codes.obj i) →
    (F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).obj i
  | 0, _ => PUnit.unit
  | n + 1, c => (tuple n (Fin.init c), c (Fin.last n))

theorem entries_tuple (n : ℕ) (c : Fin n → F.codes.obj i) : F.entries n (F.tuple n c) = c := by
  induction n with
  | zero => exact funext fun k => k.elim0
  | succ n h =>
    change Fin.snoc (α := fun _ => F.codes.obj i) (F.entries n (F.tuple n (Fin.init c))) _ = c
    rw [h]
    exact Fin.snoc_init_self c

theorem entries_res (n : ℕ) (u : C.Hom j i)
    (c : (F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).obj i) (k : Fin n) :
    F.entries n ((F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).res u c) k =
      F.codes.res u (F.entries n c k) := by
  induction n with
  | zero => exact k.elim0
  | succ n h =>
    change Fin.snoc (α := fun _ => F.codes.obj j) (F.entries n
      ((F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).res u c.1))
      (F.codes.res u c.2) k = F.codes.res u
        (Fin.snoc (α := fun _ => F.codes.obj i) (F.entries n c.1) c.2 k)
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, h]

theorem forced_listed {g : Ctx} (ρ : At F.model g i)
    (iso : Tm g (FiniteSyntax.op FiniteSyntax.U FiniteSyntax.U .prop)) (x : Tm g FiniteSyntax.U)
    (R : F.codes.obj i → Prop)
    (h : ∀ y, Forced (FiniteSyntax.app₂ iso x y) ρ ↔ R (value y ρ)) (n : ℕ)
    (c : Tm g (FiniteSyntax.pow FiniteSyntax.U n)) :
    Forced (FiniteSyntax.listed iso x n c) ρ ↔ ∃ k, R (F.entries n (value c ρ) k) := by
  induction n with
  | zero => exact ⟨fun e => (forced_bot ρ e).elim, fun ⟨k, _⟩ => k.elim0⟩
  | succ n e =>
    change Forced (.bin .disj (FiniteSyntax.listed iso x n (.un .fst c)) _) ρ ↔ _
    rw [forced_or, e, h, Fin.exists_fin_succ']
    change (∃ k, R (F.entries n (value c ρ).1 k)) ∨ R (value c ρ).2 ↔
      (∃ k : Fin n, R (Fin.snoc (α := fun _ => F.codes.obj i) (F.entries n
      (value c ρ).1) (value c ρ).2 k.castSucc)) ∨ R (Fin.snoc (α := fun _ => F.codes.obj i)
        (F.entries n (value c ρ).1) (value c ρ).2 (Fin.last n))
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- The two relations of the context, a list `c` and a code `x`. -/
def listEnv (n : ℕ) (c : (F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).obj i)
    (x : F.codes.obj i) : At F.model
      (FiniteSyntax.U :: FiniteSyntax.pow FiniteSyntax.U n :: FiniteSyntax.codeCtx) i :=
  ((At.of F.env i).cons c).cons (a := FiniteSyntax.U) x

theorem listEnv_res (n : ℕ) (u : C.Hom j i)
    (c : (F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).obj i)
    (x : F.codes.obj i) : (F.listEnv n c x).res u = F.listEnv n
      ((F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).res u c)
      (F.codes.res u x) := by
  unfold listEnv
  rw [At.res_cons, At.res_cons, At.of_res]

theorem forced_primitive (n : ℕ)
    (c : (F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).obj i)
    (x : F.codes.obj i) :
    Forced (.bin .app (.var (.s (.s (.s .z)))) (.var .z)) (F.listEnv n c x) ↔
      Primitive (F.decode x) := by
  rw [forced_value, value_app, value_var, value_var]
  change Primitive ((F.decode x).pull (post (C.id i))) ↔ _
  exact ⟨fun h => h.of_iso (pullPostId _), fun h => h.of_iso (pullPostId _).symm⟩

theorem forced_same (n : ℕ)
    (c : (F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).obj i)
    (x : F.codes.obj i) (y : Tm _ FiniteSyntax.U) :
    Forced (FiniteSyntax.app₂ (.var (.s (.s .z))) (.var .z) y) (F.listEnv n c x) ↔
      Nonempty (F.decode x ≅ F.decode (value y (F.listEnv n c x))) := by
  rw [forced_value, value_app, value_app, value_var, value_var]
  change Nonempty ((F.decode (F.codes.res (C.id i) x)).pull (post (C.id i)) ≅
    (F.decode (value y (F.listEnv n c x))).pull (post (C.id i))) ↔ _
  rw [F.codes.identity]
  exact ⟨fun ⟨d⟩ => ⟨(pullPostId _).symm ≪≫ d ≪≫ pullPostId _⟩,
    fun ⟨d⟩ => ⟨pullPostId _ ≪≫ d ≪≫ (pullPostId _).symm⟩⟩

theorem forced_listed_codes (n : ℕ)
    (c : (F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).obj i)
    (x : F.codes.obj i) :
    Forced (FiniteSyntax.listed (.var (.s (.s .z))) (.var .z) n (.var (.s .z)))
      (F.listEnv n c x) ↔ ∃ k, Nonempty (F.decode x ≅ F.decode (F.entries n c k)) := by
  rw [F.forced_listed _ _ _ (fun y => Nonempty (F.decode x ≅ F.decode y))
    (F.forced_same n c x), value_var]
  rfl

/-- The finiteness formula read at the stages of the presheaf topos. -/
theorem atMost_iff (n : ℕ) : F.AtMost n ↔ ∀ i, ∃ c : Fin n → F.codes.obj i,
    ∀ j (u : C.Hom j i) (d : F.codes.obj j), Primitive (F.decode d) →
      ∃ k, Nonempty (F.decode d ≅ (F.decode (c k)).pull (post u)) := by
  rw [AtMost, holds_forced]
  refine forall_congr' fun i => ?_
  unfold FiniteSyntax.finiteType
  rw [forced_ex]
  have step : ∀ (c : (F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).obj i),
      Forced (.bind (.all (a := FiniteSyntax.U)) (.bin .imp
        (.bin .app (.var (.s (.s (.s .z)))) (.var .z))
        (FiniteSyntax.listed (.var (.s (.s .z))) (.var .z) n (.var (.s .z)))))
        ((At.of F.env i).cons c) ↔
      ∀ j (u : C.Hom j i) (d : F.codes.obj j), Primitive (F.decode d) →
        ∃ k, Nonempty (F.decode d ≅ (F.decode (F.entries n c k)).pull (post u)) := by
    intro c
    rw [forced_all]
    have env : ∀ {j} (u : C.Hom j i) (d : F.codes.obj j),
        (((At.of F.env i).cons c).res u).cons (a := FiniteSyntax.U) d = F.listEnv n
          ((F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).res u c) d := by
      intro j u d
      rw [At.res_cons, At.of_res]
      rfl
    have same : ∀ {j} (u : C.Hom j i) (d : F.codes.obj j),
        Forced (FiniteSyntax.listed (.var (.s (.s .z))) (.var .z) n (.var (.s .z))) (F.listEnv n
          ((F.model.obj (FiniteSyntax.pow FiniteSyntax.U n) : Presheaf C).res u c) d) ↔
        ∃ k, Nonempty (F.decode d ≅ (F.decode (F.entries n c k)).pull (post u)) := by
      intro j u d
      rw [forced_listed_codes]
      refine exists_congr fun k => ?_
      rw [F.entries_res]
      obtain ⟨e⟩ := F.natural u (F.entries n c k)
      exact ⟨fun ⟨a⟩ => ⟨a ≪≫ e⟩, fun ⟨a⟩ => ⟨a ≪≫ e.symm⟩⟩
    constructor
    · intro h j u d p
      have e := h j u d
      rw [env, forced_imp] at e
      have e := e j (C.id j)
      rw [At.res_id] at e
      exact (same u d).mp (e ((F.forced_primitive _ _ _).mpr p))
    · intro h j u d
      rw [env, forced_imp]
      intro k v p
      rw [listEnv_res, ← Presheaf.compose] at p ⊢
      exact (same _ _).mpr (h k _ _ ((F.forced_primitive _ _ _).mp p))
  constructor
  · rintro ⟨c, h⟩
    exact ⟨F.entries n c, (step c).mp h⟩
  · rintro ⟨c, h⟩
    refine ⟨F.tuple n c, (step _).mpr ?_⟩
    rwa [F.entries_tuple]

variable {F}

/-- For a finite and complete family the list may consist of arbitrary spaces. -/
theorem atMost_iff_covers (hf : F.Finite) (hc : F.Complete) (n : ℕ) :
    F.AtMost n ↔ ∀ i, ∃ c : Fin n → Linear K (slice C i),
      (∀ k x, Module.Finite K ((c k).space.obj x)) ∧ Covers n i c := by
  rw [atMost_iff]
  refine forall_congr' fun i => ⟨?_, ?_⟩
  · rintro ⟨c, h⟩
    refine ⟨fun k => F.decode (c k), fun k => hf (c k), fun j u A fin prim => ?_⟩
    obtain ⟨d, ⟨e⟩⟩ := hc A fin
    obtain ⟨k, ⟨a⟩⟩ := h j u d (prim.of_iso e.symm)
    exact ⟨k, ⟨e.symm ≪≫ a⟩⟩
  · rintro ⟨c, fin, h⟩
    choose b e using fun k => hc (c k) (fin k)
    refine ⟨b, fun j u d prim => ?_⟩
    obtain ⟨k, ⟨a⟩⟩ := h j u (F.decode d) (hf d) prim
    exact ⟨k, ⟨a ≪≫ (Linear.pullFunctor (post u)).mapIso (e k).some.symm⟩⟩

/-- The truth of the formula does not depend on the choice of codes. -/
theorem atMost_congr {G : CodeFamily K C} (hf : F.Finite) (hc : F.Complete)
    (gf : G.Finite) (gc : G.Complete) (n : ℕ) : F.AtMost n ↔ G.AtMost n :=
  (atMost_iff_covers hf hc n).trans (atMost_iff_covers gf gc n).symm

/-- A longer list may be padded with any code. -/
theorem AtMost.mono (code : ∀ i, Nonempty (F.codes.obj i)) {n m : ℕ} (le : n ≤ m)
    (h : F.AtMost n) : F.AtMost m := by
  rw [atMost_iff] at h ⊢
  intro i
  obtain ⟨c, h⟩ := h i
  refine ⟨fun k => if l : k < n then c ⟨k, l⟩ else (code i).some, fun j u d prim => ?_⟩
  obtain ⟨k, e⟩ := h j u d prim
  refine ⟨Fin.castLE le k, ?_⟩
  beta_reduce
  rwa [dite_eq_left (show (Fin.castLE le k : ℕ) < n from k.2)]

theorem Complete.nonempty (hc : F.Complete) (i : C.Obj) : Nonempty (F.codes.obj i) :=
  let ⟨c, _⟩ := hc (Linear.constant (slice C i) K PUnit)
    (fun _ => inferInstanceAs (Module.Finite K PUnit))
  ⟨c⟩

#print axioms atMost_iff
#print axioms atMost_iff_covers
#print axioms atMost_congr
#print axioms AtMost.mono
end CodeFamily
end
end ToposProof.Representations
