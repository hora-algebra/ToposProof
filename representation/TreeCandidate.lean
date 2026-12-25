import representation.CodeFamily
import representation.LineFinite

/-! The internal finiteness condition for quivers with at most one path
between two vertices.

A presheaf on the slice over `i` is extended by zero to the whole category.
The value at `k` consists of the families indexed by the arrows from `k` to
`i`, of which there is at most one. The extension restricts to the given
presheaf and has no further endomorphisms, so a finite list of diagrams of
the quiver meets every primitive space over every stage. All lines, with
every orientation, satisfy the hypotheses. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits
open Parallel (Classes VertexFinite)
noncomputable section
variable {K : Type} [Field K] {C D : Small.{0}}

/-- One number bounds the classes of primitive finite-dimensional spaces over
all stages, with representatives defined over each stage. -/
def BoundedClasses (K : Type) [Field K] (C : Small.{0}) : Prop :=
  ∃ n : ℕ, ∀ i, ∃ c : Fin n → Linear K (slice C i),
    (∀ k x, Module.Finite K ((c k).space.obj x)) ∧ Covers n i c

/-- The functor which does nothing. -/
def SiteMap.same (C : Small.{0}) : SiteMap C C := ⟨fun i => i, fun u => u, fun _ => rfl, fun _ _ => rfl⟩

namespace Linear

/-- A map which is bijective at every object is an isomorphism. -/
theorem iso_of_bijective {A B : Linear K C} (f : A ⟶ B)
    (h : ∀ i, Function.Bijective (f.app i)) : Nonempty (A ≅ B) := by
  let e i := LinearEquiv.ofBijective (f.app i) (h i)
  let g : B ⟶ A := ⟨fun i => (e i).symm, fun {i j} u x => by
    apply (h i).1
    rw [f.natural]
    exact ((e i).apply_symm_apply _).trans
      (congrArg (B.space.res u) ((e j).apply_symm_apply x).symm)⟩
  exact ⟨⟨f, g, Hom.ext fun i x => (e i).symm_apply_apply x,
    Hom.ext fun i x => (e i).apply_symm_apply x⟩⟩

theorem finite_of_iso {A B : Linear K C} (d : A ≅ B) (i : C.Obj)
    (h : Module.Finite K (A.space.obj i)) : Module.Finite K (B.space.obj i) :=
  Module.Finite.of_surjective (d.hom.app i) fun x =>
    ⟨d.inv.app i x, congrArg (fun f : B ⟶ B => f.app i x) d.inv_hom_id⟩

end Linear

/-- Restriction along the identity arrow changes nothing. -/
def pullSame {i : C.Obj} (A : Linear K (slice C i)) : A.pull (post (C.id i)) ≅ A :=
  let t : Linear.SiteIso (post (C.id i)) (SiteMap.same (slice C i)) := {
    go := fun _ => ⟨C.id _, (C.id_comp _).trans (C.comp_id _).symm⟩
    back := fun _ => ⟨C.id _, (C.id_comp _).trans (C.comp_id _)⟩
    go_back := fun _ => Subtype.ext (C.id_comp _)
    back_go := fun _ => Subtype.ext (C.id_comp _)
    natural := fun u => Subtype.ext ((C.comp_id u.1).trans (C.id_comp u.1).symm) }
  Linear.pullIso t A

theorem Primitive.trivial {i : C.Obj} {A : Linear K (slice C i)} (h : Primitive A) :
    A.TrivialIdempotents := (h i (C.id i)).of_iso (pullSame A)

section Extend
variable [thin : ∀ i j, Subsingleton (C.Hom i j)] {i : C.Obj} (A : Linear K (slice C i))

open Classical in
/-- Restriction in the extension by zero. -/
def extendRes {k l : C.Obj} (u : C.Hom k l) (f : ∀ q : C.Hom l i, A.space.obj ⟨l, q⟩)
    (p : C.Hom k i) : A.space.obj ⟨k, p⟩ :=
  if h : Nonempty (C.Hom l i) then
    A.space.res (i := ⟨k, p⟩) (j := ⟨l, h.some⟩) ⟨u, Subsingleton.elim _ _⟩ (f h.some)
  else 0

theorem extendRes_on {k l : C.Obj} (u : C.Hom k l) (f : ∀ q : C.Hom l i, A.space.obj ⟨l, q⟩)
    (p : C.Hom k i) (q : C.Hom l i) : extendRes A u f p =
      A.space.res (i := ⟨k, p⟩) (j := ⟨l, q⟩) ⟨u, Subsingleton.elim _ _⟩ (f q) := by
  have h : Nonempty (C.Hom l i) := ⟨q⟩
  obtain rfl : h.some = q := Subsingleton.elim _ _
  exact dite_eq_left h

theorem extendRes_off {k l : C.Obj} (u : C.Hom k l) (f : ∀ q : C.Hom l i, A.space.obj ⟨l, q⟩)
    (h : ¬ Nonempty (C.Hom l i)) : extendRes A u f = 0 :=
  funext fun _ => dite_eq_right h

/-- Extension by zero from the slice over `i` to the whole category. -/
def extend : Linear K C where
  space := {
    obj := fun k => ∀ p : C.Hom k i, A.space.obj ⟨k, p⟩
    res := fun u f => extendRes A u f
    identity := fun k f => funext fun p =>
      (extendRes_on A _ f p p).trans (A.space.identity _ _)
    compose := fun {k l m} u v f => funext fun p => by
      by_cases h : Nonempty (C.Hom m i)
      · obtain ⟨q⟩ := h
        rw [extendRes_on A _ f p q, extendRes_on A u _ p (C.comp v q), extendRes_on A v f _ q]
        exact A.space.compose (i := ⟨k, p⟩) (j := ⟨l, C.comp v q⟩) (k := ⟨m, q⟩)
          ⟨u, Subsingleton.elim _ _⟩ ⟨v, rfl⟩ (f q)
      · rw [extendRes_off A _ f h, extendRes_off A v f h]
        by_cases r : Nonempty (C.Hom l i)
        · obtain ⟨q⟩ := r
          rw [extendRes_on A u _ p q]
          exact (map_zero (A.res _)).symm
        · rw [extendRes_off A u _ r] }
  group := fun _ => inferInstance
  action := fun _ => inferInstance
  add := fun {k l} u f g => funext fun p => by
    by_cases h : Nonempty (C.Hom l i)
    · obtain ⟨q⟩ := h
      change extendRes A u (f + g) p = extendRes A u f p + extendRes A u g p
      rw [extendRes_on A u _ p q, extendRes_on A u f p q, extendRes_on A u g p q]
      exact A.add _ _ _
    · change extendRes A u (f + g) p = extendRes A u f p + extendRes A u g p
      rw [extendRes_off A u _ h, extendRes_off A u f h, extendRes_off A u g h]
      exact (add_zero _).symm
  scale := fun {k l} u a f => funext fun p => by
    by_cases h : Nonempty (C.Hom l i)
    · obtain ⟨q⟩ := h
      change extendRes A u (a • f) p = a • extendRes A u f p
      rw [extendRes_on A u _ p q, extendRes_on A u f p q]
      exact A.scale _ _ _
    · change extendRes A u (a • f) p = a • extendRes A u f p
      rw [extendRes_off A u _ h, extendRes_off A u f h]
      exact (smul_zero _).symm

theorem extend_over : Nonempty ((extend A).over i ≅ A) := by
  let f : (extend A).over i ⟶ A := {
    app := fun x => LinearMap.proj (φ := fun p : C.Hom x.1 i => A.space.obj ⟨x.1, p⟩) x.2
    natural := fun {x y} u g => extendRes_on A u.1 g x.2 y.2 }
  refine Linear.iso_of_bijective f fun x => ⟨fun g h e => funext fun p => ?_, fun a => ?_⟩
  · obtain rfl : x.2 = p := Subsingleton.elim _ _
    exact e
  · refine ⟨fun p => (Subsingleton.elim x.2 p : x.2 = p) ▸ a, rfl⟩

theorem extend_finite (h : ∀ x, Module.Finite K (A.space.obj x)) (k : C.Obj) :
    Module.Finite K ((extend A).space.obj k) :=
  have := h
  inferInstanceAs (Module.Finite K (∀ p : C.Hom k i, A.space.obj ⟨k, p⟩))

theorem extend_trivial (h : A.TrivialIdempotents) : (extend A).TrivialIdempotents := by
  intro e he
  obtain ⟨d⟩ := extend_over A
  have r := h.of_iso d.symm ((Linear.pullFunctor (forget C i)).map e)
    (congrArg (Linear.pullFunctor (forget C i)).map he)
  refine r.imp (fun z k x => ?_) (fun o k x => ?_) <;>
    by_cases p : Nonempty (C.Hom k i)
  · exact z ⟨k, p.some⟩ x
  · exact funext fun q => (p ⟨q⟩).elim
  · exact o ⟨k, p.some⟩ x
  · exact funext fun q => (p ⟨q⟩).elim

omit A in
/-- A finite list of objects of the topos which meets every finite object
with trivial idempotents answers the question over every stage. -/
theorem bounded_of_list {n : ℕ} (R : Fin n → Linear K C)
    (fin : ∀ k i, Module.Finite K ((R k).space.obj i))
    (all : ∀ A : Linear K C, (∀ i, Module.Finite K (A.space.obj i)) → A.TrivialIdempotents →
      ∃ k, Nonempty (A ≅ R k)) : BoundedClasses K C := by
  refine ⟨n, fun i => ⟨fun k => (R k).over i, fun k x => fin k x.1, ?_⟩⟩
  intro j u A hA prim
  obtain ⟨k, ⟨d⟩⟩ := all (extend A) (extend_finite A hA) (extend_trivial A prim.trivial)
  obtain ⟨e⟩ := extend_over A
  exact ⟨k, ⟨e.symm ≪≫ (Linear.pullFunctor (forget C j)).mapIso d⟩⟩

end Extend

section Quivers
variable {Q : Type} [Quiver.{0} Q]

theorem indecomposable_of_trivial {A : Linear K (pathSite Q)} (h : A.TrivialIdempotents)
    (nz : ¬ IsZero (onEdges A)) : Indecomposable (onEdges A) := by
  refine OppRep.indecomposable_iff.mpr ⟨nz, fun f hf => ?_⟩
  let e : A ⟶ A := (pathUnit K Q A).hom ≫ OppRep.Hom.transform f ≫ (pathUnit K Q A).inv
  exact (h e (Linear.Hom.ext fun i x => OppRep.Hom.at_eq hf i x)).imp
    (fun z => OppRep.Hom.ext z) (fun o => OppRep.Hom.ext o)

/-- With at most one path between any two vertices, finitely many classes of
indecomposable diagrams give the internal condition. -/
theorem tree_bounded [∀ i j : Q, Subsingleton (Quiver.Path i j)] [Finite (Classes K Q)] :
    BoundedClasses K (pathSite Q) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option (Classes K Q))
  have : ∀ i j, Subsingleton ((pathSite Q).Hom i j) := fun i j =>
    inferInstanceAs (Subsingleton (Quiver.Path i j))
  let R : Option (Classes K Q) → Linear K (pathSite Q)
    | none => Linear.constant _ K PUnit
    | some c => (readDiagram c.out.val).object
  refine bounded_of_list (fun k => R (e.symm k)) (fun k i => ?_) (fun A hA h => ?_)
  · cases e.symm k with
    | none => exact inferInstanceAs (Module.Finite K PUnit)
    | some c => exact c.out.property.1 i
  · by_cases z : IsZero (onEdges A)
    · refine ⟨e none, ?_⟩
      rw [e.symm_apply_apply]
      have zero := (OppRep.zero_iff _).mp z
      exact Linear.iso_of_bijective
        (⟨fun _ => 0, fun _ _ => rfl⟩ : A ⟶ Linear.constant _ K PUnit)
        fun i => ⟨fun x y _ => (zero i x).trans (zero i y).symm, fun _ => ⟨0, rfl⟩⟩
    · let c : Classes K Q := Quotient.mk _
        (Parallel.realizeFinite (onEdges A) hA (indecomposable_of_trivial h z))
      refine ⟨e (some c), ?_⟩
      rw [e.symm_apply_apply]
      obtain ⟨d⟩ : Nonempty (c.out.val ≅ realize (onEdges A)) :=
        Quotient.exact (Quotient.out_eq c)
      let d' : readDiagram c.out.val ≅ onEdges A :=
        (quiverEquivalence K Q).functor.mapIso d ≪≫ (quiverEquivalence K Q).counitIso.app _
      exact ⟨pathUnit K Q A ≪≫ (fromEdges K Q).mapIso d'.symm⟩

end Quivers

namespace Line
variable {b : Bool} {o : List Bool}

/-- The old vertices as a part of the longer line. -/
def inside (b : Bool) (o : List Bool) : Line o ⥤q Line (b :: o) := ⟨old, fun a => a⟩

/-- Paths out of an old vertex stay among the old ones, up to a last step. -/
def FromOld (i : Line o) : (x : Line (b :: o)) → Quiver.Path (old i : Line (b :: o)) x → Prop
  | some j, p => ∃ q : Quiver.Path i j, p = (inside b o).mapPath q
  | none, p => ∃ (h : b = false) (q : Quiver.Path i (head o)),
      p = ((inside b o).mapPath q).cons (⟨h, rfl⟩ : old (head o) ⟶ new)

theorem from_old {i : Line o} {x : Line (b :: o)} (p : Quiver.Path (old i) x) :
    FromOld i x p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons y x p a ih =>
    match y, x, p, a, ih with
    | some _, some _, _, a, ⟨q, e⟩ => exact ⟨q.cons a, by rw [e]; rfl⟩
    | some _, none, _, ⟨h, rfl⟩, ⟨q, e⟩ => exact ⟨h, q, by rw [e]; rfl⟩
    | none, some _, _, ⟨h, _⟩, ⟨h', _⟩ => exact absurd (h.symm.trans h') Bool.noConfusion
    | none, none, _, a, _ => exact a.elim

/-- Paths out of the new vertex start with the new edge. -/
def FromNew : (x : Line (b :: o)) → Quiver.Path (new : Line (b :: o)) x → Prop
  | some j, p => ∃ (h : b = true) (q : Quiver.Path (head o) j),
      p = (Quiver.Hom.toPath (⟨h, rfl⟩ : new ⟶ old (head o))).comp ((inside b o).mapPath q)
  | none, p => p = .nil

theorem from_new {x : Line (b :: o)} (p : Quiver.Path new x) : FromNew x p := by
  induction p with
  | nil => rfl
  | @cons y x p a ih =>
    match y, x, p, a, ih with
    | some _, some _, _, a, ⟨h, q, e⟩ => exact ⟨h, q.cons a, by rw [e]; rfl⟩
    | some _, none, _, ⟨h, _⟩, ⟨h', _⟩ => exact absurd (h.symm.trans h') Bool.noConfusion
    | none, some _, _, ⟨h, rfl⟩, e => exact ⟨h, .nil, by rw [show _ = Quiver.Path.nil from e]; rfl⟩
    | none, none, _, a, _ => exact a.elim

theorem one_path : ∀ (o : List Bool) (i j : Line o), Subsingleton (Quiver.Path i j)
  | [], _, _ => ⟨fun p q => by
      cases p with
      | nil => cases q with
        | nil => rfl
        | cons _ a => exact a.elim
      | cons _ a => exact a.elim⟩
  | b :: o, i, j => ⟨fun p q => by
      have ih := one_path o
      match i, j with
      | some i, some j =>
        obtain ⟨p', rfl⟩ := from_old p
        obtain ⟨q', rfl⟩ := from_old q
        rw [Subsingleton.elim p' q']
      | some i, none =>
        obtain ⟨_, p', rfl⟩ := from_old p
        obtain ⟨_, q', rfl⟩ := from_old q
        rw [Subsingleton.elim p' q']
      | none, some j =>
        obtain ⟨_, p', rfl⟩ := from_new p
        obtain ⟨_, q', rfl⟩ := from_new q
        rw [Subsingleton.elim p' q']
      | none, none => exact (from_new p).trans (from_new q).symm⟩

instance (o : List Bool) (i j : Line o) : Subsingleton (Quiver.Path i j) := one_path o i j

end Line

/-- On every line the internal condition holds and the type is finite. -/
theorem line_agrees (K : Type) [Field K] (o : List Bool) :
    BoundedClasses K (pathSite (Line o)) ∧ Finite (Classes K (Line o)) :=
  have := line_finite K o
  ⟨tree_bounded, this⟩

/-- One arrow. -/
theorem arrow_agrees (K : Type) [Field K] :
    BoundedClasses K (pathSite (Line [true])) ∧ Finite (Classes K (Line [true])) :=
  line_agrees K _

/-- Three vertices in a row, for each of the four orientations. -/
theorem three_agrees (K : Type) [Field K] (a b : Bool) :
    BoundedClasses K (pathSite (Line [a, b])) ∧ Finite (Classes K (Line [a, b])) :=
  line_agrees K _

#print axioms bounded_of_list
#print axioms tree_bounded
#print axioms line_agrees
end
end ToposProof.Representations
