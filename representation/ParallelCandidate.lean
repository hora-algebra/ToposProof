import representation.TreeCandidate
import representation.CycleInfinite
import Mathlib.Combinatorics.Quiver.Covering

/-! The internal finiteness condition only sees the paths into each vertex.

Let φ be a map of quivers which is surjective on vertices and lifts every edge
into φ(v) uniquely to an edge into v. Then the slices over v and over φ(v) are
equivalent, and the condition passes from the first quiver to the second.

Two parallel edges are covered in this way by a line with two edges pointing
at the middle vertex. The condition therefore holds for two parallel edges,
although there are infinitely many classes of indecomposable diagrams. -/
namespace ToposProof.Representations
open CategoryTheory
open Parallel (Classes Vertex)
noncomputable section
variable {K : Type} [Field K] {C D E : Small.{0}}

/-- Between functors into a category with at most one arrow between two
objects, arrows in both directions are inverse and natural. -/
def thinIso [thin : ∀ i j, Subsingleton (C.Hom i j)] {F G : SiteMap D C}
    (go : ∀ i, C.Hom (F.obj i) (G.obj i)) (back : ∀ i, C.Hom (G.obj i) (F.obj i)) :
    Linear.SiteIso F G :=
  ⟨go, back, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩

/-- Functors in both directions, inverse up to isomorphism. -/
structure SiteEquiv (D E : Small.{0}) where
  fwd : SiteMap D E
  inv : SiteMap E D
  unit : Linear.SiteIso (fwd.then inv) (SiteMap.same D)
  counit : Linear.SiteIso (inv.then fwd) (SiteMap.same E)

namespace SiteEquiv
variable (e : SiteEquiv D E)

def there (A : Linear K E) : (A.pull e.fwd).pull e.inv ≅ A := Linear.pullIso e.counit A

def back (A : Linear K D) : (A.pull e.inv).pull e.fwd ≅ A := Linear.pullIso e.unit A

theorem trivial {A : Linear K E} (h : A.TrivialIdempotents) :
    (A.pull e.fwd).TrivialIdempotents := by
  intro f hf
  have move (d : D.Obj) (x : (A.pull e.fwd).space.obj d) :
      (A.pull e.fwd).res (e.unit.back d) ((A.pull e.fwd).res (e.unit.go d) x) = x :=
    (A.pull e.fwd).res_cancel _ _ (e.unit.back_go d) x
  refine (h.of_iso (e.there A).symm ((Linear.pullFunctor e.inv).map f)
    (congrArg (Linear.pullFunctor e.inv).map hf)).imp (fun z d x => ?_) (fun o d x => ?_)
  · rw [← move d x]
    exact (f.natural (e.unit.back d) _).trans
      ((congrArg ((A.pull e.fwd).res (e.unit.back d)) (z (e.fwd.obj d) _)).trans (map_zero _))
  · have n := (f.natural (e.unit.back d) ((A.pull e.fwd).res (e.unit.go d) x)).trans
      (congrArg ((A.pull e.fwd).res (e.unit.back d)) (o (e.fwd.obj d) _))
    exact (congrArg (f.app d) (move d x)).symm.trans (n.trans (move d x))

/-- A full functor, bijective on objects, between categories with at most one
arrow between two objects. -/
def ofThin [∀ i j, Subsingleton (D.Hom i j)] [∀ i j, Subsingleton (E.Hom i j)]
    (F : SiteMap D E) (bij : Function.Bijective F.obj)
    (full : ∀ i j, E.Hom (F.obj i) (F.obj j) → Nonempty (D.Hom i j)) : SiteEquiv D E :=
  let g := Function.surjInv bij.2
  have right (x) : F.obj (g x) = x := Function.surjInv_eq bij.2 x
  let along {x y : E.Obj} (h : x = y) : E.Hom x y := h ▸ E.id x
  let G : SiteMap E D := {
    obj := g
    hom := fun {x y} u =>
      (full _ _ (E.comp (along (right x)) (E.comp u (along (right y).symm)))).some
    id := fun _ => Subsingleton.elim _ _
    comp := fun _ _ => Subsingleton.elim _ _ }
  { fwd := F
    inv := G
    unit := thinIso (fun d => (full _ _ (along (right (F.obj d)))).some)
      (fun d => (full _ _ (along (right (F.obj d)).symm)).some)
    counit := thinIso (fun x => along (right x)) (fun x => along (right x).symm) }

end SiteEquiv

section Cover
variable {P Q : Type} [Quiver.{0} P] [Quiver.{0} Q]

instance (i : Q) (x y : (slice (pathSite Q) i).Obj) :
    Subsingleton ((slice (pathSite Q) i).Hom x y) :=
  ⟨fun u v => Subtype.ext (Quiver.Path.comp_injective_left y.2 (u.2.trans v.2.symm))⟩

variable (φ : P ⥤q Q)

/-- The map of slices given by a map of quivers. -/
def above (v : P) : SiteMap (slice (pathSite P) v) (slice (pathSite Q) (φ.obj v)) where
  obj x := ⟨φ.obj x.1, φ.mapPath x.2⟩
  hom {_ y} u := ⟨φ.mapPath u.1,
    (φ.mapPath_comp u.1 y.2).symm.trans (congrArg φ.mapPath u.2)⟩
  id _ := rfl
  comp u v := Subtype.ext (φ.mapPath_comp u.1 v.1)

/-- The last edge of a path together with the rest. -/
def lastEdge {k : Q} : (Σ j, Quiver.Path j k) → Option (Σ e : Quiver.Costar k, Σ j, Quiver.Path j e.1)
  | ⟨_, .nil⟩ => none
  | ⟨j, .cons p a⟩ => some ⟨⟨_, a⟩, ⟨j, p⟩⟩

variable {φ} (h : ∀ v, Function.Bijective (φ.costar v))
include h

theorem above_injective {v w : P} (p : Quiver.Path w v) : ∀ {w' : P} (q : Quiver.Path w' v),
    (above φ v).obj ⟨w, p⟩ = (above φ v).obj ⟨w', q⟩ →
      (⟨w, p⟩ : (slice (pathSite P) v).Obj) = ⟨w', q⟩ := by
  induction p with
  | nil =>
    intro w' q e
    cases q with
    | nil => rfl
    | cons q a =>
      have e' : none = some _ := congrArg lastEdge e
      cases e'
  | @cons l v p a ih =>
    intro w' q e
    cases q with
    | nil =>
      have e' : some _ = none := congrArg lastEdge e
      cases e'
    | @cons l' _ q b =>
      have e' := Option.some.inj (congrArg lastEdge e)
      have ab : (⟨l, a⟩ : Quiver.Costar v) = ⟨l', b⟩ := (h v).1 (congrArg Sigma.fst e')
      cases ab
      have pq := ih q (eq_of_heq (Sigma.mk.inj e').2)
      cases pq
      rfl

theorem above_surjective {j k : Q} (p : Quiver.Path j k) : ∀ (v : P) (e : k = φ.obj v),
    ∃ x, (above φ v).obj x = ⟨j, e ▸ p⟩ := by
  induction p with
  | nil =>
    rintro v rfl
    exact ⟨⟨v, .nil⟩, rfl⟩
  | @cons l k p a ih =>
    rintro v rfl
    obtain ⟨⟨l', a'⟩, e⟩ := (h v).2 ⟨l, a⟩
    cases e
    obtain ⟨⟨w, q⟩, e⟩ := ih l' rfl
    cases e
    exact ⟨⟨w, q.cons a'⟩, rfl⟩

theorem above_bijective (v : P) : Function.Bijective (above φ v).obj :=
  ⟨fun x y e => above_injective h x.2 y.2 e, fun y => above_surjective h y.2 v rfl⟩

theorem above_full (v : P) (x y : (slice (pathSite P) v).Obj)
    (u : (slice (pathSite Q) (φ.obj v)).Hom ((above φ v).obj x) ((above φ v).obj y)) :
    Nonempty ((slice (pathSite P) v).Hom x y) := by
  obtain ⟨⟨k, w⟩, e⟩ := (above_bijective h y.1).2 ⟨φ.obj x.1, u.1⟩
  have same : (above φ v).obj ⟨k, Quiver.Path.comp w y.2⟩ = (above φ v).obj x := by
    have e' := congrArg (post (C := pathSite Q) (φ.mapPath y.2)).obj e
    refine Eq.trans ?_ (e'.trans ?_)
    · exact congrArg (Sigma.mk (φ.obj k)) (φ.mapPath_comp w y.2)
    · exact congrArg (Sigma.mk (φ.obj x.1)) u.2
  have t := (above_bijective h v).1 same
  subst t
  exact ⟨⟨w, rfl⟩⟩

/-- Over v and over φ(v) there are the same paths. -/
def coverEquiv (v : P) : SiteEquiv (slice (pathSite P) v) (slice (pathSite Q) (φ.obj v)) :=
  .ofThin (above φ v) (above_bijective h v) (above_full h v)

omit h in
theorem above_post {w v : P} (r : Quiver.Path w v) (A : Linear K (slice (pathSite Q) (φ.obj v))) :
    Nonempty ((A.pull (post (C := pathSite Q) (φ.mapPath r))).pull (above φ w) ≅
      (A.pull (above φ v)).pull (post (C := pathSite P) r)) := by
  let t : Linear.SiteIso ((above φ w).then (post (C := pathSite Q) (φ.mapPath r)))
      ((post (C := pathSite P) r).then (above φ v)) :=
    thinIso
      (fun x => ⟨.nil, (Quiver.Path.nil_comp _).trans (φ.mapPath_comp x.2 r)⟩)
      (fun x => ⟨.nil, (Quiver.Path.nil_comp _).trans (φ.mapPath_comp x.2 r).symm⟩)
  exact ⟨Linear.pullIso t A⟩

theorem cover_primitive {v : P} {A : Linear K (slice (pathSite Q) (φ.obj v))}
    (prim : Primitive A) : Primitive (A.pull (above φ v)) := by
  intro w r
  obtain ⟨d⟩ := above_post r A
  exact ((coverEquiv h w).trivial (prim _ (φ.mapPath r))).of_iso d

/-- The internal condition passes along a map of quivers which is surjective
on vertices and bijective on the edges into each vertex. -/
theorem cover_bounded (onto : Function.Surjective φ.obj) (hP : BoundedClasses K (pathSite P)) :
    BoundedClasses K (pathSite Q) := by
  obtain ⟨n, hP⟩ := hP
  refine ⟨n, fun i => ?_⟩
  obtain ⟨v, rfl⟩ := onto i
  obtain ⟨c, fin, cov⟩ := hP v
  refine ⟨fun k => (c k).pull (coverEquiv h v).inv, fun k x => fin k _, ?_⟩
  intro j u A hA prim
  obtain ⟨⟨w, r⟩, e⟩ := (above_bijective h v).2 ⟨j, u⟩
  cases e
  obtain ⟨k, ⟨d⟩⟩ := cov w r (A.pull (above φ w)) (fun x => hA _) (cover_primitive h prim)
  refine ⟨k, ?_⟩
  obtain ⟨s⟩ := above_post r ((c k).pull (coverEquiv h v).inv)
  let B := ((c k).pull (coverEquiv h v).inv).pull (post (C := pathSite Q) (φ.mapPath r))
  let m : A.pull (above φ w) ≅ B.pull (above φ w) :=
    d ≪≫ (Linear.pullFunctor (post (C := pathSite P) r)).mapIso
      ((coverEquiv h v).back (c k)).symm ≪≫ s.symm
  exact ⟨((coverEquiv h w).there A).symm ≪≫
    (Linear.pullFunctor (coverEquiv h w).inv).mapIso m ≪≫ (coverEquiv h w).there B⟩

end Cover

namespace Parallel

/-- Two edges pointing at the middle vertex of a line, folded together. -/
def fold : Line [true, false] ⥤q Vertex Bool where
  obj
    | none => .target
    | some none => .source
    | some (some _) => .target
  map {i j} a := match i, j, a with
    | none, some none, _ => Parallel.edge false
    | some (some _), some none, _ => Parallel.edge true
    | none, some (some _), ⟨_, h⟩ => nomatch h
    | none, none, a => a.elim
    | some none, none, ⟨h, _⟩ => nomatch h
    | some none, some none, a => a.elim
    | some (some _), none, ⟨h, _⟩ => nomatch h
    | some none, some (some _), ⟨h, _⟩ => nomatch h
    | some (some _), some (some _), a => a.elim

theorem fold_lifts (v : Line [true, false]) : Function.Bijective (fold.costar v) := by
  match v with
  | none =>
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | _ | _, a⟩
      · exact a.elim
      · exact nomatch a.down.1
      · exact nomatch a.down.1
    · rintro ⟨_, a⟩
      cases a
  | some none =>
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | _ | ⟨⟩, a⟩ ⟨_ | _ | ⟨⟩, b⟩ e
      · obtain ⟨_⟩ := a
        obtain ⟨_⟩ := b
        rfl
      · exact b.elim
      · cases e
      · exact a.elim
      · exact a.elim
      · exact a.elim
      · cases e
      · exact b.elim
      · obtain ⟨_⟩ := a
        obtain ⟨_⟩ := b
        rfl
    · rintro ⟨_, a⟩
      cases a with
      | edge b =>
        cases b
        · exact ⟨⟨none, ⟨rfl, rfl⟩⟩, rfl⟩
        · exact ⟨⟨some (some ()), ⟨rfl, rfl⟩⟩, rfl⟩
  | some (some ()) =>
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | _ | _, a⟩
      · exact nomatch a.down.2
      · exact nomatch a.down.1
      · exact a.elim
    · rintro ⟨_, a⟩
      cases a

theorem fold_onto : Function.Surjective fold.obj
  | .source => ⟨some none, rfl⟩
  | .target => ⟨none, rfl⟩

end Parallel

/-- Two parallel edges satisfy the internal condition over every field. -/
theorem parallel_bounded (K : Type) [Field K] : BoundedClasses K (pathSite (Vertex Bool)) :=
  cover_bounded Parallel.fold_lifts Parallel.fold_onto (line_agrees K _).1

/-- The internal condition and finiteness of the external type differ for two
parallel edges, over every field. -/
theorem parallel_disagrees (K : Type) [Field K] :
    BoundedClasses K (pathSite (Vertex Bool)) ∧ ¬ Finite (Classes K (Vertex Bool)) :=
  ⟨parallel_bounded K, not_finite_iff_infinite.mpr (parallel_infinite K)⟩

#print axioms cover_bounded
#print axioms parallel_bounded
#print axioms parallel_disagrees
end
end ToposProof.Representations
