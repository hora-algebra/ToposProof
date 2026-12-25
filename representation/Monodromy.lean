import representation.CycleInfinite
import representation.LineFlags
import representation.Slices

/-! Locally constant vector spaces on a quiver and their monodromy.

An object is locally constant of rank `n` when its fibres have dimension `n`
and its restrictions are bijective. On a line, a basis at one vertex can be
carried along the edges, so such an object is constant. The same holds on
every forest with finitely many edges. If the ends of an
edge remain joined after its removal, put `K²` at every vertex, the shear
`(x, y) ↦ (x + y, y)` on this edge and the identity on all others. A global
isomorphism with a constant space would be one matrix along the remaining
edges, so the shear would be the identity. -/
namespace ToposProof.Representations
open CategoryTheory Relation
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q] {C : Small.{0}} {n : ℕ}

/-- All fibres have dimension `n` and all restrictions are bijective. -/
structure Linear.LocallyConstant (A : Linear K C) (n : ℕ) : Prop where
  finite : ∀ i, Module.Finite K (A.space.obj i)
  rank : ∀ i, Module.finrank K (A.space.obj i) = n
  bijective : ∀ {i j} (u : C.Hom i j), Function.Bijective (A.space.res u)

theorem Linear.LocallyConstant.frame {A : Linear K C} (h : A.LocallyConstant n) (i : C.Obj) :
    Nonempty (A.space.obj i ≃ₗ[K] (Fin n → K)) := by
  have := h.finite i
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [h.rank, Module.finrank_fin_fun])⟩

/-- A choice of coordinates at every stage, compatible with the restrictions. -/
def Linear.trivialize {V : Type} [AddCommGroup V] [Module K V] (A : Linear K C)
    (e : ∀ i, A.space.obj i ≃ₗ[K] V)
    (h : ∀ {i j} (u : C.Hom i j) x, e i (A.space.res u x) = e j x) :
    A ≅ Linear.constant C K V where
  hom := ⟨fun i => (e i).toLinearMap, h⟩
  inv := ⟨fun i => (e i).symm.toLinearMap, fun {i j} u x => (e i).injective (by
    refine ((e i).apply_symm_apply x).trans ?_
    exact ((h u _).trans ((e j).apply_symm_apply x)).symm)⟩
  hom_inv_id := Hom.ext fun i x => (e i).symm_apply_apply x
  inv_hom_id := Hom.ext fun i x => (e i).apply_symm_apply x

namespace OppRep

theorem restrict_bijective {R : OppRep K Q}
    (h : ∀ {i j : Q} (a : i ⟶ j), Function.Bijective (R.arrow a)) {i j : Q}
    (p : Quiver.Path i j) : Function.Bijective (R.restrict p) := by
  induction p with
  | nil => rw [restrict]; exact Function.bijective_id
  | cons p a ih => rw [restrict]; exact ih.comp (h a)

/-- A diagram with fibres `Kⁿ` and invertible edges is locally constant. -/
theorem object_locallyConstant {R : OppRep K Q} (r : ∀ i, Nonempty (R.V i ≃ₗ[K] (Fin n → K)))
    (h : ∀ {i j : Q} (a : i ⟶ j), Function.Bijective (R.arrow a)) :
    R.object.LocallyConstant n where
  finite i := (r i).elim fun e => Module.Finite.equiv e.symm
  rank i := (r i).elim fun e => e.finrank_eq.trans (Module.finrank_fin_fun K)
  bijective := restrict_bijective h

/-- Coordinates at every vertex, compatible with the edges. -/
def Trivial (R : OppRep K Q) (V : Type) [AddCommGroup V] [Module K V] : Prop :=
  ∃ e : ∀ i, R.V i ≃ₗ[K] V, ∀ {i j : Q} (a : i ⟶ j) (x : R.V j), e i (R.arrow a x) = e j x

end OppRep

/-- An object on a quiver is constant when its diagram of edges is. -/
theorem constant_iff (A : Linear K (pathSite Q)) (V : Type) [AddCommGroup V] [Module K V] :
    Nonempty (A ≅ Linear.constant (pathSite Q) K V) ↔ (onEdges A).Trivial V := by
  constructor
  · rintro ⟨d⟩
    have back (i x) : d.inv.app i (d.hom.app i x) = x :=
      congrArg (fun f : Linear.Hom A A => f.app i x) d.hom_inv_id
    have forth (i) (x : V) : d.hom.app i (d.inv.app i x) = x :=
      congrArg (fun f : Linear.Hom (Linear.constant (pathSite Q) K V) _ => f.app i x)
        d.inv_hom_id
    exact ⟨fun i => { d.hom.app i with
      invFun := d.inv.app i, left_inv := back i, right_inv := forth i },
      fun a x => d.hom.natural (Quiver.Hom.toPath a) x⟩
  · rintro ⟨e, h⟩
    refine ⟨A.trivialize e fun {i j} p x => ?_⟩
    rw [← allPaths A p x]
    induction p with
    | nil => rw [OppRep.restrict]; rfl
    | cons p a ih => rw [OppRep.restrict]; exact (ih _).trans (h a x)

/-! ## Lines -/

/-- Transport of coordinates from the old vertices to the one added at the head. -/
theorem Line.trivial {V : Type} [AddCommGroup V] [Module K V] : ∀ (o : List Bool)
    (R : OppRep K (Line o)) (_ : ∀ i, Nonempty (R.V i ≃ₗ[K] V))
    (_ : ∀ {i j : Line o} (a : i ⟶ j), Function.Bijective (R.arrow a)), R.Trivial V
  | [], R, r, _ => ⟨fun i => (r i).some, fun a => a.elim⟩
  | b :: o, R, r, h => by
    let S : OppRep K (Line o) := {
      V := fun i => R.V (old i)
      group := fun i => R.group (old i)
      action := fun i => R.action (old i)
      arrow := fun {i j} a => R.arrow (i := old i) (j := old j) a }
    obtain ⟨e, he⟩ := Line.trivial o S (fun i => r (old i))
      (fun {i j} a => h (i := old i) (j := old j) a)
    cases b with
    | true =>
      let a : (new : Line (true :: o)) ⟶ old (head o) := ⟨rfl, rfl⟩
      let t := LinearEquiv.ofBijective (R.arrow a) (h a)
      refine ⟨glue (t.symm.trans (e (head o))) e, @fun i j => ?_⟩
      refine edges (P := fun i j a => ∀ x : R.V j, glue (V := fun i => R.V i ≃ₗ[K] V)
        (t.symm.trans (e (head o))) e i (R.arrow a x) = glue (V := fun i => R.V i ≃ₗ[K] V)
        (t.symm.trans (e (head o))) e j x) (fun _ _ a => he a) (fun _ x => ?_) nofun i j
      exact congrArg (e (head o)) (t.symm_apply_apply x)
    | false =>
      let a : (old (head o) : Line (false :: o)) ⟶ new := ⟨rfl, rfl⟩
      let t := LinearEquiv.ofBijective (R.arrow a) (h a)
      refine ⟨glue (t.trans (e (head o))) e, @fun i j => ?_⟩
      exact edges (P := fun i j a => ∀ x : R.V j, glue (V := fun i => R.V i ≃ₗ[K] V)
        (t.trans (e (head o))) e i (R.arrow a x) = glue (V := fun i => R.V i ≃ₗ[K] V)
        (t.trans (e (head o))) e j x) (fun _ _ a => he a) nofun (fun _ _ => rfl) i j

/-- Every locally constant space on a line is constant, for any orientation. -/
theorem line_constant (o : List Bool) (A : Linear K (pathSite (Line o)))
    (h : A.LocallyConstant n) :
    Nonempty (A ≅ Linear.constant (pathSite (Line o)) K (Fin n → K)) :=
  (constant_iff A _).mpr
    (Line.trivial o (onEdges A) h.frame fun a => h.bijective (Quiver.Hom.toPath a))

/-! ## Forests -/

/-- No edge lies on a cycle of the underlying graph: the ends of every edge are
separated by its removal. -/
def Forest (Q : Type) [Quiver.{0} Q] : Prop :=
  ∀ {i j : Q} (a : i ⟶ j), ¬ EqvGen (fun k l => ∃ b : k ⟶ l,
    (⟨k, l, b⟩ : Σ k l : Q, k ⟶ l) ≠ ⟨i, j, a⟩) i j

open Classical in
/-- Add the edges one at a time. A new edge joins two components, and the
coordinates on one of them can be changed by an automorphism to fit the edge. -/
theorem Forest.trivial [Finite (Σ i j : Q, i ⟶ j)] (f : Forest Q) {V : Type} [AddCommGroup V]
    [Module K V] (R : OppRep K Q) (r : ∀ i, Nonempty (R.V i ≃ₗ[K] V))
    (h : ∀ {i j : Q} (a : i ⟶ j), Function.Bijective (R.arrow a)) : R.Trivial V := by
  have := Fintype.ofFinite (Σ i j : Q, i ⟶ j)
  suffices H : ∀ S : Finset (Σ i j : Q, i ⟶ j), ∃ e : ∀ i, R.V i ≃ₗ[K] V,
      ∀ (i j : Q) (a : i ⟶ j), ⟨i, j, a⟩ ∈ S → ∀ x, e i (R.arrow a x) = e j x by
    obtain ⟨e, he⟩ := H Finset.univ
    exact ⟨e, fun a => he _ _ a (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun i => (r i).some, fun _ _ _ n => absurd n (Finset.notMem_empty _)⟩
  | insert s S hs ih =>
    obtain ⟨i, j, a⟩ := s
    obtain ⟨e, he⟩ := ih
    let J := EqvGen fun k l => ∃ b : k ⟶ l, (⟨k, l, b⟩ : Σ k l : Q, k ⟶ l) ∈ S
    have sep : ¬ J i j := fun p =>
      f a (p.mono fun k l ⟨b, hb⟩ => ⟨b, fun eq => hs (eq ▸ hb)⟩)
    let t := LinearEquiv.ofBijective (R.arrow a) (h a)
    let g : V ≃ₗ[K] V := (e i).symm.trans (t.symm.trans (e j))
    let e' (k : Q) : R.V k ≃ₗ[K] V := if J i k then (e k).trans g else e k
    have on {k} (p : J i k) (x) : e' k x = g (e k x) := by simp only [e', ite_eq_left p]; rfl
    have off {k} (p : ¬ J i k) (x) : e' k x = e k x := by simp only [e', ite_eq_right p]
    refine ⟨e', fun k l b hb x => ?_⟩
    rcases Finset.mem_insert.mp hb with eq | hb
    · cases eq
      rw [on (.refl _), off sep]
      change e j (t.symm ((e i).symm (e i (t x)))) = e j x
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    · by_cases p : J i k
      · rw [on p, on (p.trans _ _ _ (.rel _ _ ⟨b, hb⟩)), he _ _ b hb]
      · rw [off p, off (fun q => p (q.trans _ _ _ ((EqvGen.rel _ _ ⟨b, hb⟩).symm _ _))),
          he _ _ b hb]

/-- Every locally constant space on a forest with finitely many edges is constant. -/
theorem forest_constant [Finite (Σ i j : Q, i ⟶ j)] (f : Forest Q) (A : Linear K (pathSite Q))
    (h : A.LocallyConstant n) :
    Nonempty (A ≅ Linear.constant (pathSite Q) K (Fin n → K)) :=
  (constant_iff A _).mpr
    (f.trivial (onEdges A) h.frame fun a => h.bijective (Quiver.Hom.toPath a))

/-! ## Edges on a cycle -/

/-- The matrix with rows `(1, 1)` and `(0, 1)`. -/
def unipotent (K : Type) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun x := ![x 0 + x 1, x 1]
  map_add' x y := by
    ext i
    fin_cases i
    · exact add_add_add_comm _ _ _ _
    · rfl
  map_smul' a x := by
    ext i
    fin_cases i
    · exact (mul_add a _ _).symm
    · rfl

theorem unipotent_bijective : Function.Bijective (unipotent K) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x => ![x 0 - x 1, x 1], fun x => ?_, fun x => ?_⟩
  all_goals
    ext i
    fin_cases i <;> simp [unipotent]

theorem unipotent_ne : unipotent K ≠ LinearMap.id := by
  intro h
  have e := congrFun (LinearMap.congr_fun h ![0, 1]) 0
  simp [unipotent] at e

section Twist
variable (mark : ∀ ⦃i j : Q⦄, (i ⟶ j) → Prop)

open Classical in
/-- `K²` at every vertex, the shear on marked edges and the identity elsewhere. -/
def twist (K : Type) [Field K] : OppRep K Q where
  V _ := Fin 2 → K
  arrow a := if mark a then unipotent K else LinearMap.id

variable {mark} in
theorem twist_marked {i j : Q} {a : i ⟶ j} (h : mark a) :
    (twist mark K).arrow a = unipotent K := ite_eq_left h

variable {mark} in
theorem twist_plain {i j : Q} {a : i ⟶ j} (h : ¬ mark a) :
    (twist mark K).arrow a = LinearMap.id := ite_eq_right h

theorem twist_locallyConstant : (twist mark K).object.LocallyConstant 2 := by
  refine OppRep.object_locallyConstant (fun _ => ⟨.refl _ _⟩) fun a => ?_
  by_cases ha : mark a
  · rw [twist_marked ha]
    exact unipotent_bijective
  · rw [twist_plain ha]
    exact Function.bijective_id

variable {mark}

/-- Coordinates agree along unmarked edges. -/
theorem twist_not_constant {i j : Q} (a : i ⟶ j) (ha : mark a)
    (join : EqvGen (Marked.Plain mark) i j) :
    ¬ Nonempty ((twist mark K).object ≅ Linear.constant (pathSite Q) K (Fin 2 → K)) := by
  intro d
  obtain ⟨e, h⟩ := (constant_iff _ _).mp d
  have edge {k l : Q} (b : k ⟶ l) (x : Fin 2 → K) :
      e k ((twist mark K).arrow b x) = e l x :=
    (congrArg (e k) (oneEdge K Q (twist mark K) b x).symm).trans (h b x)
  have same {k l : Q} (p : EqvGen (Marked.Plain mark) k l) :
      ∀ x : Fin 2 → K, e k x = e l x := by
    induction p with
    | rel k l b =>
      obtain ⟨b, hb⟩ := b
      intro x
      have := edge b x
      rwa [twist_plain hb] at this
    | refl => exact fun _ => rfl
    | symm _ _ _ ih => exact fun x => (ih x).symm
    | trans _ _ _ _ _ ih ih' => exact fun x => (ih x).trans (ih' x)
  refine unipotent_ne (K := K) (LinearMap.ext fun x => (e i).injective ?_)
  have := edge a x
  rw [twist_marked ha] at this
  exact this.trans (same join x).symm

end Twist

/-- On every quiver with an edge whose ends remain joined after its removal,
over every field, some locally constant space of rank two is not constant. -/
theorem edge_monodromy (K : Type) [Field K] {i j : Q} (a : i ⟶ j)
    (h : EqvGen (fun k l => ∃ b : k ⟶ l,
      (⟨k, l, b⟩ : Σ k l : Q, k ⟶ l) ≠ ⟨i, j, a⟩) i j) :
    ∃ A : Linear K (pathSite Q), A.LocallyConstant 2 ∧
      ¬ Nonempty (A ≅ Linear.constant (pathSite Q) K (Fin 2 → K)) :=
  ⟨_, twist_locallyConstant (fun k l b => (⟨k, l, b⟩ : Σ k l : Q, k ⟶ l) = ⟨i, j, a⟩),
    twist_not_constant a rfl h⟩

/-- The closing edge of a cycle. -/
def Cycle.closing (c : Bool) (o : List Bool) ⦃i j : Cycle c o⦄ (a : i ⟶ j) : Prop :=
  Sum.isRight (α := Line.Edge o i j) a

theorem Cycle.joined (c : Bool) (o : List Bool) (i j : Cycle c o) :
    EqvGen (Marked.Plain (Cycle.closing c o)) i j := by
  have h (i : Line o) : EqvGen (Marked.Plain (Cycle.closing c o)) (Line.head o : Cycle c o) i :=
    (Line.connected o i).mono fun _ _ ⟨a⟩ => ⟨Sum.inl a, by simp [closing]⟩
  exact ((h i).symm _ _).trans _ _ _ (h j)

/-- On every orientation of a cycle the identity on the line and the shear on
the closing edge give a locally constant space which is not constant. -/
theorem cycle_monodromy (K : Type) [Field K] (c : Bool) (o : List Bool) :
    (twist (Cycle.closing c o) K).object.LocallyConstant 2 ∧
      ¬ Nonempty ((twist (Cycle.closing c o) K).object ≅
        Linear.constant (pathSite (Cycle c o)) K (Fin 2 → K)) := by
  refine ⟨twist_locallyConstant _, ?_⟩
  cases c
  · exact twist_not_constant (i := Line.head o) (j := Line.last o) (Sum.inr ⟨rfl, rfl⟩) rfl
      (Cycle.joined _ _ _ _)
  · exact twist_not_constant (i := Line.last o) (j := Line.head o) (Sum.inr ⟨rfl, rfl⟩) rfl
      (Cycle.joined _ _ _ _)

#print axioms line_constant
#print axioms forest_constant
#print axioms edge_monodromy
#print axioms cycle_monodromy
end
end ToposProof.Representations
