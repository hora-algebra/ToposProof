import representation.FreeFormula
import representation.IsoFormula
import representation.Monodromy

/-! The internal formula "the map p from E to V has a linear section". At a
stage `i` a witness is a section over the slice over `i`, so the formula is valid
exactly when `p` splits locally. A global witness is a global section.

If `V` internally has a finite basis and `p` is onto at every stage, the formula
is valid: the slice over `i` has a last object, a section there is chosen fibrewise
and transported along the restrictions of `V`, which are bijective. Extensions of
such spaces can fail to split only for want of a global witness. On a cycle the constant
line has a self-extension, the unipotent block of size two, which splits internally and
has no global section. -/
namespace ToposProof.FiniteSyntax

/-- The operations on `V` and on `W`, and a map from `W` to `V`. -/
abbrev splitCtx : Ctx := .arr W V :: isoCtx

/-- The variable `s : V → W` is linear and `p (s x) = x` for all `x`. -/
def sectionOf : Form (.arr V W :: splitCtx) :=
  .bin .conj
    (respects (.var .z) (.var (.s (.s .z))) (.var (.s (.s (.s .z))))
      (.var (.s (.s (.s (.s .z))))) (.var (.s (.s (.s (.s (.s .z)))))))
    (cancels (.var .z) (.var (.s .z)))

/-- There is a linear section of `p`. -/
def splits : Form splitCtx := .bind (.ex (a := .arr V W)) sectionOf

/-- The equation `x + x = x`. -/
def vanishes {g : Ctx} (plus : Tm g (op V V V)) (x : Tm g V) : Form g :=
  .bin .eq (app₂ plus x x) x

/-- With maps `f : V → W` and `p : W → V` in context, the sequence `0 → V → W → V → 0` is
exact. Zero is recognized by the equation `z + z = z`. -/
def shortExact : Form (.arr V W :: splitCtx) :=
  .bin .conj
    (.bin .conj
      (.bind (.all (a := V)) (.bind (.all (a := V)) (.bin .imp
        (.bin .eq (.bin .app (.var (.s (.s .z))) (.var (.s .z)))
          (.bin .app (.var (.s (.s .z))) (.var .z)))
        (.bin .eq (.var (.s .z)) (.var .z)))))
      (.bind (.all (a := V)) (.bind (.ex (a := W)) (.bin .eq
        (.bin .app (.var (.s (.s (.s .z)))) (.var .z)) (.var (.s .z))))))
    (.bin .conj
      (.bind (.all (a := V)) (vanishes (.var (.s (.s (.s .z))))
        (.bin .app (.var (.s (.s .z))) (.bin .app (.var (.s .z)) (.var .z)))))
      (.bind (.all (a := W)) (.bin .imp
        (vanishes (.var (.s (.s (.s .z)))) (.bin .app (.var (.s (.s .z))) (.var .z)))
        (.bind (.ex (a := V)) (.bin .eq
          (.bin .app (.var (.s (.s .z))) (.var .z)) (.var (.s .z)))))))

end ToposProof.FiniteSyntax

namespace ToposProof.Representations
open CategoryTheory Presheaf Base Model FiniteSyntax
noncomputable section
variable {K : Type} [Field K] {C : Small.{0}} {i j : C.Obj} {A E : Linear K C}

/-- The parameters of the formulas given by a global linear map. -/
def splitEnv (p : E ⟶ A) : (isoModel A E).Env splitCtx (category C).one :=
  (isoEnv A E).cons (a := .arr W V) (named (Linear.Hom.map p))

/-- The parameters of `sectionOf` at a stage. -/
def sectionAt (p : E ⟶ A) (φ : (expo A.space E.space).obj i) :
    At (isoModel A E) (.arr V W :: splitCtx) i :=
  (At.of (splitEnv p) i).cons (a := .arr V W) φ

/-- The family is linear and a section of `p` at every arrow into the stage. -/
structure SectionAt (p : E ⟶ A) (φ : (expo A.space E.space).obj i) : Prop where
  add : ∀ j (u : C.Hom j i) (x y : A.space.obj j), φ.run u (x + y) = φ.run u x + φ.run u y
  scale : ∀ j (u : C.Hom j i) (c : K) (x : A.space.obj j), φ.run u (c • x) = c • φ.run u x
  right : ∀ j (u : C.Hom j i) (x : A.space.obj j), p.app j (φ.run u x) = x

theorem forced_sectionOf (p : E ⟶ A) (φ : (expo A.space E.space).obj i) :
    Forced sectionOf (sectionAt p φ) ↔ SectionAt p φ := by
  have r := forced_respects (M := isoModel A E) (a := V) (b := W) (.var .z)
    (.var (.s (.s .z))) (.var (.s (.s (.s .z)))) (.var (.s (.s (.s (.s .z)))))
    (.var (.s (.s (.s (.s (.s .z)))))) (sectionAt p φ) A.plus A.smul E.plus E.smul
    (value_var _ _) (value_var _ _) (value_var _ _) (value_var _ _)
  rw [sectionOf, forced_and, forced_cancels, r, value_var, value_var]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.add, h.scale⟩, h.right⟩⟩

/-- Restriction of a map to the slice over a stage. -/
abbrev overMap (p : E ⟶ A) (i : C.Obj) : E.over i ⟶ A.over i :=
  (Linear.pullFunctor (forget C i)).map p

/-- Witnesses at `i` are the sections over the slice. -/
def stageSections (p : E ⟶ A) (i : C.Obj) :
    { s : A.over i ⟶ E.over i // s ≫ overMap p i = 𝟙 (A.over i) } ≃
      { φ : (expo A.space E.space).obj i // Forced sectionOf (sectionAt p φ) } where
  toFun s := ⟨familyOf s.1, (forced_sectionOf p _).mpr {
    add := fun _ _ _ _ => map_add _ _ _
    scale := fun _ _ _ _ => map_smul _ _ _
    right := fun j u x => congrArg (fun f : A.over i ⟶ A.over i => f.app ⟨j, u⟩ x) s.2 }⟩
  invFun φ :=
    have h := (forced_sectionOf p _).mp φ.2
    ⟨mapOf φ.1 h.add h.scale, Linear.Hom.ext fun z x => h.right z.1 z.2 x⟩
  left_inv _ := Subtype.ext (Linear.Hom.ext fun _ _ => rfl)
  right_inv _ := rfl

theorem forced_splits (p : E ⟶ A) (i : C.Obj) : Forced splits (At.of (splitEnv p) i) ↔
    ∃ s : A.over i ⟶ E.over i, s ≫ overMap p i = 𝟙 (A.over i) := by
  rw [splits, forced_ex]
  exact ⟨fun ⟨φ, h⟩ => ⟨_, ((stageSections p i).symm ⟨φ, h⟩).2⟩,
    fun ⟨s, h⟩ => ⟨_, (stageSections p i ⟨s, h⟩).2⟩⟩

/-- The formula is valid exactly when `p` has a section over the slice over every stage. -/
theorem splits_formula (p : E ⟶ A) : Holds (eval splits (splitEnv p)) ↔
    ∀ i, ∃ s : A.over i ⟶ E.over i, s ≫ overMap p i = 𝟙 (A.over i) :=
  (holds_forced _ _).trans (forall_congr' (forced_splits p))

/-! ## Global witnesses -/

/-- The parameters of `sectionOf` given by a global point of the exponential. -/
def sectionEnv (p : E ⟶ A) (f : Map (const C PUnit) (expo A.space E.space)) :
    (isoModel A E).Env (.arr V W :: splitCtx) (category C).one :=
  (splitEnv p).cons (a := .arr V W) f

theorem sectionEnv_at (p : E ⟶ A) (f : Map (const C PUnit) (expo A.space E.space))
    (i : C.Obj) : At.of (sectionEnv p f) i = sectionAt p (f.app PUnit.unit) := by
  apply At.ext
  intro _ v
  match v with
  | .z => rfl
  | .s _ => rfl

/-- Global sections are the global witnesses. -/
def globalSections (p : E ⟶ A) : { s : A ⟶ E // s ≫ p = 𝟙 A } ≃
    { f : Map (const C PUnit) (expo A.space E.space) //
      Holds (eval sectionOf (sectionEnv p f)) } where
  toFun s := ⟨named (Linear.Hom.map s.1), (holds_forced _ _).mpr fun i => by
    rw [sectionEnv_at]
    exact (stageSections p i ⟨overMap s.1 i,
      congrArg (Linear.pullFunctor (forget C i)).map s.2⟩).2⟩
  invFun f :=
    have h := fun i => (forced_sectionOf p _).mp ((sectionEnv_at p f.1 i) ▸
      (holds_forced _ _).mp f.2 i)
    ⟨{ app := fun i => {
          toFun := (f.1.app (i := i) PUnit.unit).run (C.id i)
          map_add' := (h i).add _ _
          map_smul' := (h i).scale _ _ }
       natural := point_natural f.1 }, Linear.Hom.ext fun i x => (h i).right _ _ x⟩
  left_inv _ := Subtype.ext (Linear.Hom.ext fun _ _ => rfl)
  right_inv f := Subtype.ext
    (Map.ext fun _ _ => Family.ext fun _ u x => (point_run f.1 u x).symm)

/-- The predicate `sectionOf` has a global witness. -/
def GlobalWitness (p : E ⟶ A) : Prop :=
  ∃ f : Map (const C PUnit) (expo A.space E.space), Holds (eval sectionOf (sectionEnv p f))

theorem globalWitness_iff (p : E ⟶ A) : GlobalWitness p ↔ ∃ s : A ⟶ E, s ≫ p = 𝟙 A :=
  ⟨fun ⟨f, h⟩ => ⟨_, ((globalSections p).symm ⟨f, h⟩).2⟩,
    fun ⟨s, h⟩ => ⟨_, (globalSections p ⟨s, h⟩).2⟩⟩

theorem GlobalWitness.internal {p : E ⟶ A} (h : GlobalWitness p) :
    Holds (eval splits (splitEnv p)) := by
  obtain ⟨s, e⟩ := (globalWitness_iff p).mp h
  exact (splits_formula p).mpr fun i =>
    ⟨overMap s i, congrArg (Linear.pullFunctor (forget C i)).map e⟩

/-! ## Spaces with bijective restrictions -/

/-- A map onto a space with bijective restrictions splits internally. -/
theorem splits_of_bijective (p : E ⟶ A) (sur : ∀ i, Function.Surjective (p.app i))
    (bij : ∀ {i j} (u : C.Hom j i), Function.Bijective (A.space.res u)) :
    Holds (eval splits (splitEnv p)) := by
  refine (splits_formula p).mpr fun i => ?_
  obtain ⟨t, ht⟩ := (p.app i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (sur i))
  let r {j} (u : C.Hom j i) : A.space.obj i ≃ₗ[K] A.space.obj j := .ofBijective (A.res u) (bij u)
  have rr {j} (u : C.Hom j i) (x : A.space.obj i) : (r u).symm (A.space.res u x) = x :=
    (r u).symm_apply_apply x
  refine ⟨⟨fun z => (E.res z.2).comp (t.comp (r z.2).symm.toLinearMap), fun {w z} u x => ?_⟩,
    Linear.Hom.ext fun z x => ?_⟩
  · obtain ⟨x, rfl⟩ := (bij z.2).2 x
    change E.space.res w.2 (t ((r w.2).symm (A.space.res u.1 (A.space.res z.2 x)))) =
      E.space.res u.1 (E.space.res z.2 (t ((r z.2).symm (A.space.res z.2 x))))
    rw [← A.space.compose, ← E.space.compose, u.2, rr, rr]
  · obtain ⟨x, rfl⟩ := (bij z.2).2 x
    change p.app z.1 (E.space.res z.2 (t ((r z.2).symm (A.space.res z.2 x)))) =
      A.space.res z.2 x
    rw [rr, p.natural]
    exact congrArg (A.space.res z.2) (LinearMap.congr_fun ht x)

/-- Every extension of an internally finite free space splits internally. -/
theorem splits_of_finiteFree (n : ℕ) (h : Holds (eval (finiteFree n) A.symbols.ops))
    (p : E ⟶ A) (sur : ∀ i, Function.Surjective (p.app i)) :
    Holds (eval splits (splitEnv p)) :=
  splits_of_bijective p sur fun u => ((A.finiteFree_iff_rank n).mp h).2 _ _ u

/-! ## Exactness -/

/-- Exactness of `0 → A → E → A → 0` at every stage. -/
structure Linear.ShortExact (ι : A ⟶ E) (p : E ⟶ A) : Prop where
  injective : ∀ i, Function.Injective (ι.app i)
  surjective : ∀ i, Function.Surjective (p.app i)
  exact : ∀ i, LinearMap.range (ι.app i) = LinearMap.ker (p.app i)

/-- The parameters of `shortExact` given by two maps. -/
abbrev exactEnv (ι : A ⟶ E) (p : E ⟶ A) :
    (isoModel A E).Env (.arr V W :: splitCtx) (category C).one :=
  sectionEnv p (named (Linear.Hom.map ι))

section Exactness
variable {g : Ctx}

theorem forced_all_all_imp {M : Model (category C)} {a b : Ty} (p q : Form (b :: a :: g))
    (ρ : At M g i) : Forced (.bind .all (.bind .all (.bin .imp p q))) ρ ↔
      ∀ j (u : C.Hom j i) (x : (M.obj a : Presheaf C).obj j) (y : (M.obj b : Presheaf C).obj j),
        Forced p (((ρ.res u).cons x).cons y) → Forced q (((ρ.res u).cons x).cons y) := by
  rw [forced_all_all]
  constructor
  · intro h j u x y hp
    have e := (forced_imp _ _ _).mp (h j u x y) j (C.id j)
    rw [At.res_id] at e
    exact e hp
  · intro h j u x y
    refine (forced_imp _ _ _).mpr fun k v => ?_
    rw [At.res_cons, At.res_cons, At.res_comp]
    exact h k _ _ _

variable {ρ : At (isoModel A E) g i}

theorem forced_vanishes {q : Tm g (op V V V)}
    (h : value q ρ = (named₂ A.plus).app (i := i) PUnit.unit) (x : Tm g V) :
    Forced (vanishes q x) ρ ↔ (show A.space.obj i from value x ρ) = 0 := by
  rw [vanishes, forced_eq, value_named₂ (M := isoModel A E) (a := V) (b := V) (c := V) A.plus _ _ h]
  change @HAdd.hAdd (A.space.obj i) _ _ _ (value x ρ) (value x ρ) = value x ρ ↔ _
  exact add_eq_left

theorem value_in {ι : A ⟶ E} {t : Tm g (.arr V W)}
    (h : value t ρ = (named (Linear.Hom.map ι)).app (i := i) PUnit.unit) (x : Tm g V) :
    value (.bin .app t x) ρ = ι.app i (value x ρ) := by
  rw [value_app, h]
  rfl

theorem value_out {p : E ⟶ A} {t : Tm g (.arr W V)}
    (h : value t ρ = (named (Linear.Hom.map p)).app (i := i) PUnit.unit) (x : Tm g W) :
    value (.bin .app t x) ρ = p.app i (value x ρ) := by
  rw [value_app, h]
  rfl

end Exactness

/-- The formula `shortExact` expresses exactness at every stage. -/
theorem shortExact_formula (ι : A ⟶ E) (p : E ⟶ A) :
    Holds (eval shortExact (exactEnv ι p)) ↔ Linear.ShortExact ι p := by
  have key (i : C.Obj) : Forced shortExact (At.of (exactEnv ι p) i) ↔
      ((∀ j (_ : C.Hom j i) (x y : A.space.obj j), ι.app j x = ι.app j y → x = y) ∧
        ∀ j (_ : C.Hom j i) (x : A.space.obj j), ∃ y, p.app j y = x) ∧
      (∀ j (_ : C.Hom j i) (x : A.space.obj j), p.app j (ι.app j x) = 0) ∧
        ∀ j (_ : C.Hom j i) (y : E.space.obj j), p.app j y = 0 → ∃ x, ι.app j x = y := by
    rw [shortExact, forced_and, forced_and, forced_and, forced_all_all_imp, forced_all, forced_all,
      forced_all_imp]
    simp only [At.of_res]
    refine and_congr (and_congr ?_ ?_) (and_congr ?_ ?_)
    · refine forall_congr' fun j => forall_congr' fun u => forall_congr' fun x =>
        forall_congr' fun y => imp_congr ?_ ?_
      · rw [forced_eq, value_in (ι := ι) (value_var _ _),
          value_in (ι := ι) (value_var _ _), value_var, value_var]
        rfl
      · rw [forced_eq, value_var, value_var]
        rfl
    · refine forall_congr' fun j => forall_congr' fun u => forall_congr' fun x => ?_
      rw [forced_ex]
      refine exists_congr fun y => ?_
      rw [forced_eq, value_out (p := p) (value_var _ _), value_var, value_var]
      rfl
    · refine forall_congr' fun j => forall_congr' fun u => forall_congr' fun x => ?_
      rw [forced_vanishes (value_var _ _), value_out (p := p) (value_var _ _),
        value_in (ι := ι) (value_var _ _), value_var]
      rfl
    · refine forall_congr' fun j => forall_congr' fun u => forall_congr' fun y =>
        imp_congr ?_ ?_
      · rw [forced_vanishes (value_var _ _), value_out (p := p) (value_var _ _),
          value_var]
        rfl
      · rw [forced_ex]
        refine exists_congr fun x => ?_
        rw [forced_eq, value_in (ι := ι) (value_var _ _), value_var, value_var]
        rfl
  rw [holds_forced]
  constructor
  · intro h
    have h (i) := (key i).mp (h i)
    refine ⟨fun i => (h i).1.1 i (C.id i), fun i => (h i).1.2 i (C.id i), fun i =>
      le_antisymm ?_ ((h i).2.2 i (C.id i))⟩
    rintro _ ⟨x, rfl⟩
    exact (h i).2.1 i (C.id i) x
  · intro h i
    refine (key i).mpr ⟨⟨fun j _ => h.injective j, fun j _ => h.surjective j⟩,
      fun j _ x => ?_, fun j _ y z => ?_⟩
    · exact (h.exact j).le ⟨x, rfl⟩
    · exact (h.exact j).ge z

/-! ## A block of size two -/

section Block
open OppRep
variable {Q : Type} [Quiver.{0} Q] {mark : ∀ ⦃i j : Q⦄, (i ⟶ j) → Prop}

theorem twist_last {i j : Q} (a : i ⟶ j) (x : Fin 2 → K) :
    (twist mark K).arrow a x 1 = x 1 := by
  by_cases h : mark a
  · rw [twist_marked h]
    rfl
  · rw [twist_plain h]
    rfl

theorem twist_first {i j : Q} (a : i ⟶ j) (x : K) :
    (twist mark K).arrow a (Pi.single 0 x : Fin 2 → K) = (Pi.single 0 x : Fin 2 → K) := by
  by_cases h : mark a
  · rw [twist_marked h]
    change ![(Pi.single 0 x : Fin 2 → K) 0 + (Pi.single 0 x : Fin 2 → K) 1,
      (Pi.single 0 x : Fin 2 → K) 1] = _
    funext k
    fin_cases k <;> simp
  · rw [twist_plain h]
    rfl

/-- The vectors with last coordinate zero. -/
def lineIn (K : Type) [Field K] (mark : ∀ ⦃i j : Q⦄, (i ⟶ j) → Prop) :
    Linear.constant (pathSite Q) K K ⟶ (twist mark K).object where
  app _ := LinearMap.single K (fun _ : Fin 2 => K) 0
  natural {i j} q x := by
    change (Pi.single 0 x : Fin 2 → K) = (twist mark K).restrict q (Pi.single 0 x)
    induction q with
    | nil =>
      rw [OppRep.restrict]
      rfl
    | cons q a ih =>
      rw [OppRep.restrict]
      exact (ih x).trans (congrArg ((twist mark K).restrict q) (twist_first (K := K) a x).symm)

/-- The last coordinate. -/
def lineOut (K : Type) [Field K] (mark : ∀ ⦃i j : Q⦄, (i ⟶ j) → Prop) :
    (twist mark K).object ⟶ Linear.constant (pathSite Q) K K where
  app _ := LinearMap.proj 1
  natural {i j} q x := by
    change (twist mark K).restrict q x 1 = x 1
    induction q with
    | nil =>
      rw [OppRep.restrict]
      rfl
    | cons q a ih =>
      rw [OppRep.restrict]
      exact (ih _).trans (twist_last a x)

theorem line_exact : Linear.ShortExact (lineIn K mark) (lineOut K mark) where
  injective _ := Pi.single_injective (M := fun _ : Fin 2 => K) 0
  surjective _ x := ⟨![0, x], rfl⟩
  exact _ := by
    refine le_antisymm ?_ fun (x : Fin 2 → K) (h : x 1 = 0) => ⟨x 0, funext fun k => ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact Pi.single_eq_of_ne (M := fun _ : Fin 2 => K) one_ne_zero y
    · change (Pi.single 0 (x 0) : Fin 2 → K) k = x k
      fin_cases k
      · simp
      · simp [h]

/-- If the ends of a marked edge are joined by unmarked ones, there is no global section. -/
theorem line_no_section {i j : Q} (a : i ⟶ j) (ha : mark a)
    (join : Relation.EqvGen (Marked.Plain mark) i j) : ¬ GlobalWitness (lineOut K mark) := by
  rw [globalWitness_iff]
  rintro ⟨s, e⟩
  let y (i : Q) : Fin 2 → K := s.app i (1 : K)
  have last (i) : y i 1 = 1 := congrArg (fun f : Linear.constant (pathSite Q) K K ⟶ _ =>
    f.app i (1 : K)) e
  have edge {k l : Q} (b : k ⟶ l) : y k = (twist mark K).arrow b (y l) :=
    (s.natural (Quiver.Hom.toPath b) (1 : K)).trans (oneEdge K Q (twist mark K) b _)
  have same {k l : Q} (p : Relation.EqvGen (Marked.Plain mark) k l) : y k = y l := by
    induction p with
    | rel k l b =>
      obtain ⟨b, hb⟩ := b
      exact (edge b).trans (by rw [twist_plain hb]; rfl)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have k := congrFun (edge a) 0
  rw [twist_marked ha, same join] at k
  change y j 0 = y j 0 + y j 1 at k
  rw [last] at k
  exact one_ne_zero (left_eq_add.mp k)

end Block

/-- On every cycle and over every field the constant line has a self-extension that
splits internally and has no global section. -/
theorem cycle_block (K : Type) [Field K] (c : Bool) (o : List Bool) :
    let p := lineOut K (Cycle.closing c o)
    Linear.ShortExact (lineIn K (Cycle.closing c o)) p ∧
      Holds (eval splits (splitEnv p)) ∧ ¬ GlobalWitness p := by
  refine ⟨line_exact, splits_of_bijective _ line_exact.surjective
    fun _ => Function.bijective_id, ?_⟩
  cases c
  · exact line_no_section (i := Line.head o) (j := Line.last o) (Sum.inr ⟨rfl, rfl⟩) rfl
      (Cycle.joined _ _ _ _)
  · exact line_no_section (i := Line.last o) (j := Line.head o) (Sum.inr ⟨rfl, rfl⟩) rfl
      (Cycle.joined _ _ _ _)

#print axioms splits_formula
#print axioms globalSections
#print axioms globalWitness_iff
#print axioms splits_of_finiteFree
#print axioms shortExact_formula
#print axioms cycle_block
end
end ToposProof.Representations
