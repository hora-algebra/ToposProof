import representation.Pointwise
import representation.ParallelCandidate
import representation.ValenceTwo

/-! The internal language only sees the slices of the base category.

Let F : D → C be a functor such that every arrow into F(i) is the image of
exactly one arrow into i. Every type of the language, interpreted over D and
over C from sorts which correspond along F, has the same elements over i and
over F(i). The correspondence is a relation defined by recursion on the type:
equality at the sorts, componentwise at products, agreement on all arrows into
i at the truth values, and preservation of related arguments at function
types. All terms preserve it. If F is also surjective on objects, the same
formulas hold in the two presheaf topoi.

Two parallel edges are covered in this way by a line with two edges pointing
at the middle vertex. The line has finitely many classes of indecomposable
diagrams, the parallel edges have infinitely many. No set of formulas about
the constant field can therefore characterise finite representation type. -/
namespace ToposProof.Representations
open Presheaf Base Model
noncomputable section
variable {C D : Small.{0}}

/-- Every arrow into `F i` is the image of exactly one arrow into `i`. -/
def Etale (F : SiteMap D C) : Prop :=
  ∀ i, Function.Bijective
    (fun x : Σ j, D.Hom j i => (⟨F.obj x.1, F.hom x.2⟩ : Σ k, C.Hom k (F.obj i)))

namespace Etale
variable {F : SiteMap D C} (h : Etale F) {i : D.Obj}
include h

theorem elim {P : ∀ k, C.Hom k (F.obj i) → Prop}
    (p : ∀ j (u : D.Hom j i), P (F.obj j) (F.hom u)) : ∀ k w, P k w := by
  intro k w
  obtain ⟨⟨j, u⟩, e⟩ := (h i).2 ⟨k, w⟩
  cases e
  exact p j u

/-- Data on the arrows into `F i` can be given on the arrows into `i`. -/
theorem extend {T : ∀ k, C.Hom k (F.obj i) → Type}
    (t : ∀ j (u : D.Hom j i), T (F.obj j) (F.hom u)) :
    ∃ s : ∀ k w, T k w, ∀ j u, s (F.obj j) (F.hom u) = t j u := by
  have one (p : Σ k, C.Hom k (F.obj i)) : ∃ v : T p.1 p.2, ∀ j (u : D.Hom j i)
      (e : (⟨F.obj j, F.hom u⟩ : Σ k, C.Hom k (F.obj i)) = p),
      Eq.rec (motive := fun q _ => T q.1 q.2) (t j u) e = v := by
    obtain ⟨⟨j, u⟩, rfl⟩ := (h i).2 p
    refine ⟨t j u, fun j' u' e => ?_⟩
    have same : (⟨j', u'⟩ : Σ j, D.Hom j i) = ⟨j, u⟩ := (h i).1 e
    cases same
    rfl
  choose s hs using one
  exact ⟨fun k w => s ⟨k, w⟩, fun j u => (hs _ j u rfl).symm⟩

end Etale

/-- Restriction of the sorts along `F`. -/
def pullSpace (F : SiteMap D C) (A : Presheaf C) : Presheaf D where
  obj i := A.obj (F.obj i)
  res u := A.res (F.hom u)
  identity i x := by rw [F.id]; exact A.identity _ x
  compose u v x := by rw [F.comp]; exact A.compose _ _ x

def pullModel (F : SiteMap D C) (M : Model (category C)) : Model (category D) :=
  ⟨fun n => pullSpace F (M.atom n)⟩

variable (F : SiteMap D C) (M : Model (category C))

/-- Elements of a type over `i` and over `F i` which correspond to each other. -/
def Rel : (a : Ty) → {i : D.Obj} → ((pullModel F M).obj a : Presheaf D).obj i →
    (M.obj a : Presheaf C).obj (F.obj i) → Prop
  | .atom _, _, x, y => x = y
  | .one, _, _, _ => True
  | .prop, i, s, t => ∀ j (u : D.Hom j i), Sieve.mem (i := i) s u ↔
      Sieve.mem (i := F.obj i) t (F.hom u)
  | .prod a b, _, x, y => Rel a x.1 y.1 ∧ Rel b x.2 y.2
  | .arr a b, i, f, g => ∀ j (u : D.Hom j i) x y, Rel a x y →
      Rel b (Family.run (i := i) f u x) (Family.run (i := F.obj i) g (F.hom u) y)

variable {F M}

theorem Rel.res : ∀ (a : Ty) {i j : D.Obj} (v : D.Hom j i)
    {x : ((pullModel F M).obj a : Presheaf D).obj i} {y : (M.obj a : Presheaf C).obj (F.obj i)},
    Rel F M a x y → Rel F M a (((pullModel F M).obj a : Presheaf D).res v x)
      ((M.obj a : Presheaf C).res (F.hom v) y)
  | .atom n, _, _, v, _, _, h => congrArg ((M.atom n : Presheaf C).res (F.hom v)) h
  | .one, _, _, _, _, _, _ => True.intro
  | .prop, _, _, v, _, y, h => fun j u => by
      have e := h j (D.comp u v)
      rw [F.comp] at e
      exact e
  | .prod a b, _, _, v, _, _, h => ⟨Rel.res a v h.1, Rel.res b v h.2⟩
  | .arr a b, _, _, v, _, _, h => fun j u x y hx => by
      have e := h j (D.comp u v) x y hx
      rw [F.comp] at e
      exact e

/-- The relation is the graph of a bijection. -/
structure Matches (F : SiteMap D C) (M : Model (category C)) (a : Ty) : Prop where
  right : ∀ {i} (x : ((pullModel F M).obj a : Presheaf D).obj i), ∃ y, Rel F M a x y
  left : ∀ {i} (y : (M.obj a : Presheaf C).obj (F.obj i)), ∃ x, Rel F M a x y
  right_unique : ∀ {i} {x : ((pullModel F M).obj a : Presheaf D).obj i} {y z},
    Rel F M a x y → Rel F M a x z → y = z
  left_unique : ∀ {i} {x y : ((pullModel F M).obj a : Presheaf D).obj i} {z},
    Rel F M a x z → Rel F M a y z → x = y

theorem matches_prop (h : Etale F) : Matches F M .prop where
  right {i} s := by
    obtain ⟨t, ht⟩ := h.extend (i := i) (T := fun _ _ => Prop)
      (fun _ u => Sieve.mem (i := i) s u)
    refine ⟨(⟨fun {k} w => t k w, fun {j k} u v => ?_⟩ : Sieve (F.obj i)), fun j u => ?_⟩
    · revert k
      refine h.elim (P := fun j u => ∀ {k} (v : C.Hom k j), t j u → t k (C.comp v u))
        (fun j u {k} v => ?_) j u
      refine h.elim (P := fun k v => t _ (F.hom u) → t k (C.comp v (F.hom u)))
        (fun k v => ?_) k v
      rw [← F.comp, ht, ht]
      exact Sieve.down (i := i) s u v
    · exact Iff.of_eq (ht j u).symm
  left {i} t := ⟨(⟨fun u => Sieve.mem (i := F.obj i) t (F.hom u), fun u v m => by
    rw [F.comp]
    exact Sieve.down (i := F.obj i) t _ _ m⟩ : Sieve i), fun _ _ => Iff.rfl⟩
  right_unique {i} s y z hy hz := Sieve.ext (i := F.obj i)
    (h.elim fun j u => (hy j u).symm.trans (hz j u))
  left_unique {i} x y z hx hy := Sieve.ext (i := i) fun j u => (hx j u).trans (hy j u).symm

theorem matches_arr (h : Etale F) {a b : Ty} (ha : Matches F M a) (hb : Matches F M b) :
    Matches F M (.arr a b) where
  right {i} f := by
    let B : Presheaf C := M.obj b
    let A : Presheaf C := M.obj a
    let f' : Family ((pullModel F M).obj a) ((pullModel F M).obj b) i := f
    obtain ⟨g, hg⟩ := h.extend (i := i) (T := fun k _ => A.obj k → B.obj k)
      (fun j u y => (hb.right (f'.run u (ha.left (i := j) y).choose)).choose)
    have key {j} (u : D.Hom j i) {x y} (r : Rel F M a x y) :
        Rel F M b (f'.run u x) (g _ (F.hom u) y) := by
      rw [hg, ha.left_unique r (ha.left y).choose_spec]
      exact (hb.right _).choose_spec
    refine ⟨(⟨fun {k} w => g k w, fun {j k} u v y => ?_⟩ : Family A B (F.obj i)),
      fun j u x y r => key u r⟩
    revert k
    revert y
    refine h.elim (P := fun j u => ∀ (y : A.obj j) {k} (v : C.Hom k j),
      B.res v (g j u y) = g k (C.comp v u) (A.res v y)) (fun j u y {k} v => ?_) j u
    refine h.elim (P := fun k v => B.res v (g _ (F.hom u) y) =
      g k (C.comp v (F.hom u)) (A.res v y)) (fun k v => ?_) k v
    obtain ⟨x, r⟩ := ha.left y
    rw [← F.comp]
    refine hb.right_unique ?_ (key (D.comp v u) (Rel.res a v r))
    rw [← f'.natural]
    exact Rel.res b v (key u r)
  left {i} g := by
    let g' : Family (M.obj a) (M.obj b) (F.obj i) := g
    choose go hgo using @ha.right
    choose back hback using @hb.left
    refine ⟨(⟨fun u x => back (g'.run (F.hom u) (go x)), fun {j k} u v x => ?_⟩ :
      Family ((pullModel F M).obj a) ((pullModel F M).obj b) i), fun j u x y r => ?_⟩
    · refine hb.left_unique (Rel.res b v (hback _)) ?_
      rw [g'.natural, ← F.comp, ha.right_unique (Rel.res a v (hgo x)) (hgo _)]
      exact hback _
    · rw [ha.right_unique r (hgo x)]
      exact hback _
  right_unique {i} f y z hy hz := Family.ext (i := F.obj i) (h.elim fun j u y' => by
    obtain ⟨x, r⟩ := ha.left y'
    exact hb.right_unique (hy j u x y' r) (hz j u x y' r))
  left_unique {i} x y z hx hy := Family.ext (i := i) fun j u x' => by
    obtain ⟨y', r⟩ := ha.right x'
    exact hb.left_unique (hx j u x' y' r) (hy j u x' y' r)

theorem matches_all (h : Etale F) : ∀ a, Matches F M a
  | .atom _ => ⟨fun x => ⟨x, rfl⟩, fun y => ⟨y, rfl⟩, fun e e' => e.symm.trans e',
      fun e e' => e.trans e'.symm⟩
  | .one => ⟨fun _ => ⟨PUnit.unit, True.intro⟩, fun _ => ⟨PUnit.unit, True.intro⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩
  | .prop => matches_prop h
  | .prod a b =>
      have ha := matches_all h a
      have hb := matches_all h b
      ⟨fun x => ⟨((ha.right x.1).choose, (hb.right x.2).choose),
          (ha.right x.1).choose_spec, (hb.right x.2).choose_spec⟩,
        fun y => ⟨((ha.left y.1).choose, (hb.left y.2).choose),
          (ha.left y.1).choose_spec, (hb.left y.2).choose_spec⟩,
        fun r s => Prod.ext (ha.right_unique r.1 s.1) (hb.right_unique r.2 s.2),
        fun r s => Prod.ext (ha.left_unique r.1 s.1) (hb.left_unique r.2 s.2)⟩
  | .arr a b => matches_arr h (matches_all h a) (matches_all h b)

section Terms
variable {g : Ctx} {a b : Ty}

/-- The value of an abstraction, applied after a change of stage. -/
theorem value_lam {N : Model (category C)} {i j : C.Obj} (t : Tm (a :: g) b) (ρ : At N g i)
    (u : C.Hom j i) (x : (N.obj a : Presheaf C).obj j) :
    Family.run (i := i) (value (.bind .lam t) ρ) u x = value t ((ρ.res u).cons x) := by
  rw [value, value, At.env_cons, At.env_res, ← eval_pair]
  change (show Map (prod (rep i) (N.obj a)) (N.obj b) from eval t (ρ.env.up a)).app
      (C.comp u (C.id i), x) =
    (show Map (prod (rep i) (N.obj a)) (N.obj b) from eval t (ρ.env.up a)).app
      (C.comp (C.id j) u, (N.obj a : Presheaf C).res (C.id j) x)
  rw [C.comp_id, C.id_comp, Presheaf.identity]

theorem value_mem {N : Model (category C)} {i j : C.Obj} (p : Form g) (ρ : At N g i)
    (u : C.Hom j i) : Sieve.mem (i := i) (value p ρ) u ↔ Forced p (ρ.res u) := by
  rw [Forced, eval_value, value_res]
  refine Iff.trans ?_ (element_holds (ident (truthValues C))
    (restrictSieve u (show Sieve i from value p ρ))).symm
  change _ ↔ Sieve.mem (i := i) (value p ρ) (C.comp (C.id j) u)
  rw [C.id_comp]

/-- Parameters over `i` and over `F i` which correspond to each other. -/
def Related {i : D.Obj} (ρ : At (pullModel F M) g i) (σ : At M g (F.obj i)) : Prop :=
  ∀ {a} (v : Var g a), Rel F M a (ρ.get v) (σ.get v)

theorem Related.res {i j : D.Obj} {ρ : At (pullModel F M) g i} {σ : At M g (F.obj i)}
    (r : Related ρ σ) (u : D.Hom j i) : Related (ρ.res u) (σ.res (F.hom u)) :=
  fun v => Rel.res _ u (r v)

theorem Related.cons {i : D.Obj} {ρ : At (pullModel F M) g i} {σ : At M g (F.obj i)}
    (r : Related ρ σ) {x : ((pullModel F M).obj a : Presheaf D).obj i}
    {y : (M.obj a : Presheaf C).obj (F.obj i)} (e : Rel F M a x y) :
    Related (ρ.cons x) (σ.cons y) := by
  intro _ v
  cases v with
  | z => exact e
  | s v => exact r v

theorem rel_formula {p : Form g} (h : ∀ {i} {ρ : At (pullModel F M) g i} {σ : At M g (F.obj i)},
    Related ρ σ → (Forced p ρ ↔ Forced p σ)) {i : D.Obj} {ρ : At (pullModel F M) g i}
    {σ : At M g (F.obj i)} (r : Related ρ σ) : Rel F M .prop (value p ρ) (value p σ) :=
  fun _ u => (value_mem p ρ u).trans ((h (r.res u)).trans (value_mem p σ (F.hom u)).symm)

theorem forced_of_rel {p : Form g} {i : D.Obj} {ρ : At (pullModel F M) g i}
    {σ : At M g (F.obj i)} (h : Rel F M .prop (value p ρ) (value p σ)) :
    Forced p ρ ↔ Forced p σ := by
  have e := (value_mem p ρ (D.id i)).symm.trans ((h i (D.id i)).trans (value_mem p σ _))
  rwa [F.id, At.res_id, At.res_id] at e

/-- Terms carry corresponding parameters to corresponding values. -/
theorem rel_value (h : Etale F) (t : Tm g a) : ∀ {i : D.Obj} {ρ : At (pullModel F M) g i}
    {σ : At M g (F.obj i)}, Related ρ σ → Rel F M a (value t ρ) (value t σ) := by
  induction t with
  | var v =>
    intro i ρ σ r
    rw [value_var, value_var]
    exact r v
  | lit k =>
    cases k with
    | unit => exact fun _ => True.intro
    | top => exact rel_formula fun _ => iff_of_true (forced_top _) (forced_top _)
    | bot => exact rel_formula fun _ => iff_of_false (forced_bot _) (forced_bot _)
  | un f t ih =>
    cases f with
    | fst => exact fun r => (ih r).1
    | snd => exact fun r => (ih r).2
  | bin f s t hs ht =>
    cases f with
    | pair => exact fun r => ⟨hs r, ht r⟩
    | app =>
      intro i ρ σ r
      have e := hs r i (D.id i) _ _ (ht r)
      rw [F.id] at e
      rw [value_app, value_app]
      exact e
    | eq =>
      refine rel_formula fun {i ρ σ} r => ?_
      rw [forced_eq, forced_eq]
      constructor
      · intro e
        have l := hs r
        rw [e] at l
        exact (matches_all h _).right_unique l (ht r)
      · intro e
        have l := hs r
        rw [e] at l
        exact (matches_all h _).left_unique l (ht r)
    | conj =>
      refine rel_formula fun r => ?_
      rw [forced_and, forced_and, forced_of_rel (hs r), forced_of_rel (ht r)]
    | disj =>
      refine rel_formula fun r => ?_
      rw [forced_or, forced_or, forced_of_rel (hs r), forced_of_rel (ht r)]
    | imp =>
      refine rel_formula fun r => ?_
      rw [forced_imp, forced_imp]
      constructor
      · exact fun e => h.elim fun j u hp =>
          (forced_of_rel (ht (r.res u))).mp (e j u ((forced_of_rel (hs (r.res u))).mpr hp))
      · exact fun e j u hp =>
          (forced_of_rel (ht (r.res u))).mpr (e _ _ ((forced_of_rel (hs (r.res u))).mp hp))
  | bind f t ih =>
    cases f with
    | lam =>
      intro i ρ σ r j u x y e
      rw [value_lam, value_lam]
      exact ih (Related.cons (r.res u) e)
    | all =>
      refine rel_formula fun r => ?_
      rw [forced_all, forced_all]
      constructor
      · refine fun e => h.elim fun j u y => ?_
        obtain ⟨x, hx⟩ := (matches_all h _).left y
        exact (forced_of_rel (ih (Related.cons (r.res u) hx))).mp (e j u x)
      · intro e j u x
        obtain ⟨y, hy⟩ := (matches_all h _).right x
        exact (forced_of_rel (ih (Related.cons (r.res u) hy))).mpr (e _ _ y)
    | ex =>
      refine rel_formula fun r => ?_
      rw [forced_ex, forced_ex]
      constructor
      · rintro ⟨x, e⟩
        obtain ⟨y, hy⟩ := (matches_all h _).right x
        exact ⟨y, (forced_of_rel (ih (r.cons hy))).mp e⟩
      · rintro ⟨y, e⟩
        obtain ⟨x, hx⟩ := (matches_all h _).left y
        exact ⟨x, (forced_of_rel (ih (r.cons hx))).mpr e⟩

/-- Formulas with corresponding global parameters hold in both topoi or in neither. -/
theorem etale_holds (h : Etale F) (onto : Function.Surjective F.obj)
    (ρ : M.Env g (category C).one) (ρ' : (pullModel F M).Env g (category D).one)
    (r : ∀ i, Related (At.of ρ' i) (At.of ρ (F.obj i))) (p : Form g) :
    Holds (eval p ρ') ↔ Holds (eval p ρ) := by
  rw [holds_forced, holds_forced]
  constructor
  · intro e k
    obtain ⟨i, rfl⟩ := onto k
    exact (forced_of_rel (rel_value h p (r i))).mp (e i)
  · exact fun e i => (forced_of_rel (rel_value h p (r i))).mpr (e _)

end Terms

/-- Every sort is a constant presheaf. -/
def constModel (C : Small.{0}) (X : ℕ → Type) : Model (category C) := ⟨fun n => const C (X n)⟩

theorem etale_closed (h : Etale F) (onto : Function.Surjective F.obj) (X : ℕ → Type)
    (p : Form []) : Holds (eval p ((constModel D X).taut [])) ↔
      Holds (eval p ((constModel C X).taut [])) :=
  etale_holds (M := constModel C X) h onto _ _ (fun _ => by intro _ v; cases v) p

/-! The language of the constant field. -/

/-- The sort 0 is the field, all other sorts are the natural numbers. -/
def fieldSorts (K : Type) : ℕ → Type
  | 0 => K
  | _ + 1 => ℕ

/-- Addition, multiplication, negation, zero and one. -/
abbrev fieldCtx : Ctx :=
  let r := Ty.atom 0
  [.arr r (.arr r r), .arr r (.arr r r), .arr r r, r, r]

def fieldEnv (K : Type) [Field K] (C : Small.{0}) :
    (constModel C (fieldSorts K)).Env fieldCtx (category C).one :=
  ((constModel C (fieldSorts K)).taut []).cons (a := .atom 0) (point C (1 : K))
  |>.cons (a := .atom 0) (point C (0 : K))
  |>.cons (a := .arr (.atom 0) (.atom 0)) (named (negMap C K))
  |>.cons (a := .arr (.atom 0) (.arr (.atom 0) (.atom 0)))
    (named₂ (binaryMap C (· * · : K → K → K)))
  |>.cons (a := .arr (.atom 0) (.arr (.atom 0) (.atom 0)))
    (named₂ (binaryMap C (· + · : K → K → K)))

theorem field_related (K : Type) [Field K] (F : SiteMap D C) (i : D.Obj) :
    Related (F := F) (M := constModel C (fieldSorts K))
      (At.of (fieldEnv K D) i) (At.of (fieldEnv K C) (F.obj i)) := by
  intro _ v
  match v with
  | .z =>
    rintro _ _ x _ rfl _ _ y _ rfl
    rfl
  | .s .z =>
    rintro _ _ x _ rfl _ _ y _ rfl
    rfl
  | .s (.s .z) =>
    rintro _ _ x _ rfl
    rfl
  | .s (.s (.s .z)) => rfl
  | .s (.s (.s (.s .z))) => rfl

theorem etale_field (K : Type) [Field K] (h : Etale F) (onto : Function.Surjective F.obj)
    (p : Form fieldCtx) : Holds (eval p (fieldEnv K D)) ↔ Holds (eval p (fieldEnv K C)) :=
  etale_holds (M := constModel C (fieldSorts K)) h onto (fieldEnv K C) (fieldEnv K D)
    (field_related K F) p

section Quivers
open Parallel (Classes Vertex)
variable {P Q : Type} [Quiver.{0} P] [Quiver.{0} Q]

/-- The functor on paths given by a map of quivers. -/
def pathMap (φ : P ⥤q Q) : SiteMap (pathSite P) (pathSite Q) where
  obj := φ.obj
  hom u := φ.mapPath u
  id _ := rfl
  comp u v := φ.mapPath_comp u v

theorem pathMap_etale {φ : P ⥤q Q} (h : ∀ v, Function.Bijective (φ.costar v)) :
    Etale (pathMap φ) := above_bijective h

/-- A line with two edges pointing at the middle vertex and two parallel edges
satisfy the same formulas about the constant field. -/
theorem same_formulas (K : Type) [Field K] (p : Form fieldCtx) :
    Holds (eval p (fieldEnv K (pathSite (Line [true, false])))) ↔
      Holds (eval p (fieldEnv K (pathSite (Vertex Bool)))) :=
  etale_field K (pathMap_etale Parallel.fold_lifts) Parallel.fold_onto p

theorem parallel_valenceTwo : ValenceTwo (Vertex Bool) where
  vertices := by
    refine Finite.of_surjective (fun b : Bool => if b then .source else .target) ?_
    rintro (_ | _)
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  edges := by
    refine Finite.of_surjective
      (fun b : Bool => (⟨.target, .source, Parallel.edge b⟩ : Σ i j : Vertex Bool, i ⟶ j)) ?_
    rintro ⟨_, _, ⟨b⟩⟩
    exact ⟨b, rfl⟩
  nonempty := ⟨.source⟩
  connected i j := by
    have e : Relation.EqvGen (fun i j : Vertex Bool => Nonempty (i ⟶ j)) .target .source :=
      .rel _ _ ⟨Parallel.edge true⟩
    cases i <;> cases j
    · exact .refl _
    · exact e.symm
    · exact e
    · exact .refl _
  valence i := by
    let label {i j : Vertex Bool} : Parallel.Edge Bool i j → Bool := fun | .edge b => b
    let side : Ends (Vertex Bool) i → Bool := Sum.elim (fun x => label x.2) (fun x => label x.2)
    have inj : Function.Injective side := by
      rintro (⟨_, ⟨a⟩⟩ | ⟨_, ⟨a⟩⟩) y e
      · rcases y with ⟨_, ⟨b⟩⟩ | ⟨_, y⟩
        · obtain rfl : a = b := e
          rfl
        · cases y
      · rcases y with ⟨_, y⟩ | ⟨_, ⟨b⟩⟩
        · cases y
        · obtain rfl : a = b := e
          rfl
    simpa using Nat.card_le_card_of_injective _ inj

/-- No set of formulas about the constant field characterises finite
representation type, even for connected quivers with at most two edge ends at
each vertex. -/
theorem no_internal_criterion (K : Type) [Field K] :
    ¬ ∃ Φ : Set (Form fieldCtx), ∀ (Q : Type) [Quiver.{0} Q], ValenceTwo Q →
      ((∀ p ∈ Φ, Holds (eval p (fieldEnv K (pathSite Q)))) ↔ Finite (Classes K Q)) := by
  rintro ⟨Φ, h⟩
  have line := (h (Line [true, false]) (Line.valenceTwo _)).mpr (line_finite K _)
  have := (h (Vertex Bool) parallel_valenceTwo).mp
    fun p hp => (same_formulas K p).mp (line p hp)
  exact not_finite_iff_infinite.mpr (parallel_infinite K) this

end Quivers

#print axioms etale_holds
#print axioms etale_closed
#print axioms same_formulas
#print axioms no_internal_criterion
end
end ToposProof.Representations
