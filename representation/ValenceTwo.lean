import representation.LineQuiver
import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Relation

/-! Lines and cycles are exactly the finite connected quivers in which at most
two edge ends meet at each vertex.

Take a walk without repeated vertices of maximal length. At an inner vertex
both ends belong to the walk. An edge leaving the walk would start at one of
its two extreme vertices and make it longer. Since the quiver is connected,
the walk therefore visits every vertex, and an edge outside the walk can only
join its two extreme vertices. There is at most one such edge. -/
namespace ToposProof.Representations

/-- A bijection on vertices and compatible bijections on edges. -/
structure QuiverIso (P Q : Type) [Quiver.{0} P] [Quiver.{0} Q] where
  vertex : P ≃ Q
  edge : ∀ i j : P, (i ⟶ j) ≃ (vertex i ⟶ vertex j)

/-- The same data as an isomorphism in the category of quivers. -/
def QuiverIso.toQuiv {P Q : Type} [Quiver.{0} P] [Quiver.{0} Q] (f : QuiverIso P Q) :
    CategoryTheory.Quiv.of P ≅ CategoryTheory.Quiv.of Q :=
  CategoryTheory.Quiv.isoOfEquiv f.vertex f.edge

/-- The edge ends at a vertex. A loop contributes one end to each summand. -/
abbrev Ends (Q : Type) [Quiver.{0} Q] (i : Q) : Type := (Σ j, i ⟶ j) ⊕ (Σ j, j ⟶ i)

/-- Finite, connected as an undirected graph, at most two edge ends at each vertex. -/
structure ValenceTwo (Q : Type) [Quiver.{0} Q] : Prop where
  vertices : Finite Q
  edges : Finite (Σ i j : Q, i ⟶ j)
  nonempty : Nonempty Q
  connected : ∀ i j : Q, Relation.EqvGen (fun i j => Nonempty (i ⟶ j)) i j
  valence : ∀ i : Q, Nat.card (Ends Q i) ≤ 2

namespace Walks
variable {V E : Type} (u : E → Bool → V)

/-- `u x true` is the source of `x` and `u x false` its target. The walk runs
through `p 0, …, p n`, and `b k` tells whether the edge `e k` points forward. -/
structure Walk (n : ℕ) (p : ℕ → V) (e : ℕ → E) (b : ℕ → Bool) : Prop where
  left : ∀ k < n, u (e k) (b k) = p k
  right : ∀ k < n, u (e k) (!b k) = p (k + 1)
  inj : ∀ k ≤ n, ∀ l ≤ n, p k = p l → k = l

def Maximal (n : ℕ) : Prop := ∀ m p e b, Walk u m p e b → m ≤ n

/-- No three different ends at one vertex. -/
def Two : Prop := ∀ x a y b z c, u x a = u y b → u x a = u z c →
  (x = y ∧ a = b) ∨ (x = z ∧ a = c) ∨ (y = z ∧ b = c)

def push {A : Type} (a : A) (s : ℕ → A) : ℕ → A
  | 0 => a
  | k + 1 => s k

variable {u} {n : ℕ} {p : ℕ → V} {e : ℕ → E} {b : ℕ → Bool}

theorem Walk.cons (w : Walk u n p e b) {x : E} {a : Bool} (h : u x (!a) = p 0)
    (new : ∀ k ≤ n, p k ≠ u x a) : Walk u (n + 1) (push (u x a) p) (push x e) (push a b) where
  left k hk := by
    cases k with
    | zero => rfl
    | succ k => exact w.left k (by omega)
  right k hk := by
    cases k with
    | zero => exact h
    | succ k => exact w.right k (by omega)
  inj k hk l hl q := by
    cases k <;> cases l
    · rfl
    · exact absurd q.symm (new _ (by omega))
    · exact absurd q (new _ (by omega))
    · exact congrArg _ (w.inj _ (by omega) _ (by omega) q)

theorem Walk.rev (w : Walk u n p e b) :
    Walk u n (fun k => p (n - k)) (fun k => e (n - 1 - k)) (fun k => !b (n - 1 - k)) where
  left k hk := by
    have := w.right (n - 1 - k) (by omega)
    rwa [show n - 1 - k + 1 = n - k by omega] at this
  right k hk := by
    have := w.left (n - 1 - k) (by omega)
    simpa [show n - (k + 1) = n - 1 - k by omega] using this
  inj k hk l hl q := by
    have := w.inj _ (by omega) _ (by omega) q
    omega

theorem Walk.start (w : Walk u n p e b) (m : Maximal u n) {x : E} {a : Bool}
    (h : u x a = p 0) : ∃ k ≤ n, p k = u x (!a) := by
  by_contra c
  push Not at c
  have := m _ _ _ _ (w.cons (x := x) (a := !a) (by simpa using h) c)
  omega

theorem Walk.edge_inj (w : Walk u n p e b) {k l : ℕ} (hk : k < n) (hl : l < n)
    (q : e k = e l) : k = l := by
  have a := w.left k hk
  have a' := w.right k hk
  have c := w.left l hl
  have c' := w.right l hl
  rw [q] at a a'
  by_cases h : b k = b l
  · rw [h] at a
    exact w.inj _ (by omega) _ (by omega) (a.symm.trans c)
  · have h' : b k = !b l := by cases hb : b k <;> cases hb' : b l <;> simp_all
    rw [h'] at a a'
    rw [Bool.not_not] at a'
    have := w.inj _ (by omega) _ (by omega) (a.symm.trans c')
    have := w.inj _ (by omega) _ (by omega) (a'.symm.trans c)
    omega

theorem Walk.inner (w : Walk u n p e b) (two : Two u) {k : ℕ} (hk : 0 < k) (hn : k < n)
    {x : E} {a : Bool} (h : u x a = p k) : ∃ l < n, x = e l := by
  have r := w.right (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at r
  rcases two x a (e k) (b k) (e (k - 1)) (!b (k - 1)) (h.trans (w.left k hn).symm)
    (h.trans r.symm) with q | q | q
  · exact ⟨k, hn, q.1⟩
  · exact ⟨k - 1, by omega, q.1⟩
  · have := w.edge_inj hn (by omega) q.1
    omega

/-- The other end of an edge at a vertex of a maximal walk is on the walk. -/
theorem Walk.closed (w : Walk u n p e b) (two : Two u) (m : Maximal u n) {k : ℕ} (hk : k ≤ n)
    {x : E} {a : Bool} (h : u x a = p k) : ∃ l ≤ n, p l = u x (!a) := by
  by_cases h0 : k = 0
  · exact w.start m (h0 ▸ h)
  by_cases h1 : k = n
  · obtain ⟨l, _, q⟩ := w.rev.start m (x := x) (a := a) (by simpa [h1] using h)
    exact ⟨n - l, by omega, q⟩
  · obtain ⟨l, hl, rfl⟩ := w.inner two (by omega) (by omega) h
    by_cases q : a = b l
    · exact ⟨l + 1, by omega, by rw [q, w.right l hl]⟩
    · have q' : (!a) = b l := by cases a <;> cases hb : b l <;> simp_all
      exact ⟨l, by omega, by rw [q', w.left l hl]⟩

theorem Walk.all (w : Walk u n p e b) (two : Two u) (m : Maximal u n)
    (conn : ∀ i j, Relation.EqvGen (fun i j => ∃ x, u x true = i ∧ u x false = j) i j) (v : V) :
    ∃ k ≤ n, p k = v := by
  have key (i j : V) : (∃ k ≤ n, p k = i) ↔ ∃ k ≤ n, p k = j := by
    induction conn i j with
    | rel i j h =>
      obtain ⟨x, rfl, rfl⟩ := h
      exact ⟨fun ⟨_, hk, h⟩ => w.closed two m hk h.symm,
        fun ⟨_, hk, h⟩ => w.closed two m hk h.symm⟩
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  exact (key (p 0) v).1 ⟨0, by omega, rfl⟩

/-- An edge outside the walk joins the two extreme vertices. -/
theorem Walk.extra (w : Walk u n p e b) (two : Two u) (all : ∀ v, ∃ k ≤ n, p k = v) {x : E}
    (hx : ∀ k < n, x ≠ e k) : ∃ c, u x c = p n ∧ u x (!c) = p 0 := by
  have ends (a : Bool) : u x a = p 0 ∨ u x a = p n := by
    obtain ⟨k, hk, h⟩ := all (u x a)
    by_cases h0 : k = 0
    · exact .inl (h0 ▸ h.symm)
    by_cases h1 : k = n
    · exact .inr (h1 ▸ h.symm)
    · obtain ⟨l, hl, q⟩ := w.inner two (by omega) (by omega) h.symm
      exact absurd q (hx l hl)
  by_cases hn : n = 0
  · subst hn
    exact ⟨true, by simpa using ends true, by simpa using ends false⟩
  have apart {v : V} {f : E} {d : Bool} (h : u f d = v) (hf : x ≠ f) :
      ¬ (u x true = v ∧ u x false = v) := by
    rintro ⟨h1, h2⟩
    rcases two x true x false f d (h1.trans h2.symm) (h1.trans h.symm) with q | q | q
    · exact absurd q.2 (by simp)
    · exact hf q.1
    · exact hf q.1
  have a0 := apart (w.left 0 (by omega)) (hx _ (by omega))
  have an := apart (w.right (n - 1) (by omega)) (hx _ (by omega))
  rw [show n - 1 + 1 = n by omega] at an
  rcases ends true with h | h <;> rcases ends false with h' | h'
  · exact absurd ⟨h, h'⟩ a0
  · exact ⟨false, h', h⟩
  · exact ⟨true, h, h'⟩
  · exact absurd ⟨h, h'⟩ an

theorem Walk.extra_unique (w : Walk u n p e b) (two : Two u) (all : ∀ v, ∃ k ≤ n, p k = v)
    {x y : E} (hx : ∀ k < n, x ≠ e k) (hy : ∀ k < n, y ≠ e k) : x = y := by
  obtain ⟨c, h, h'⟩ := w.extra two all hx
  obtain ⟨d, g, g'⟩ := w.extra two all hy
  by_cases hn : n = 0
  · subst hn
    rcases two x c x (!c) y d (h.trans h'.symm) (h.trans g.symm) with q | q | q
    · exact absurd q.2 (by simp)
    · exact q.1
    · exact q.1
  · rcases two x (!c) y (!d) (e 0) (b 0) (h'.trans g'.symm)
      (h'.trans (w.left 0 (by omega)).symm) with q | q | q
    · exact q.1
    · exact absurd q.1 (hx 0 (by omega))
    · exact absurd q.1 (hy 0 (by omega))

theorem exists_maximal [Finite V] [Nonempty V] [Nonempty E] (u : E → Bool → V) :
    ∃ n p e b, Walk u n p e b ∧ Maximal u n := by
  classical
  have bound : ∀ m p e b, Walk u m p e b → m < Nat.card V := by
    intro m p e b w
    have := Nat.card_le_card_of_injective (fun k : Fin (m + 1) => p k) fun k l q =>
      Fin.ext (w.inj k (by omega) l (by omega) q)
    simpa using this
  have start : ∃ p e b, Walk u 0 p e b :=
    ⟨fun _ => Classical.arbitrary V, fun _ => Classical.arbitrary E, fun _ => true,
      fun _ h => absurd h (by omega), fun _ h => absurd h (by omega), fun _ _ _ _ _ => by omega⟩
  let S := fun n => ∃ p e b, Walk u n p e b
  have h := Nat.findGreatest_spec (P := S) (Nat.zero_le (Nat.card V)) start
  obtain ⟨p, e, b, w⟩ := h
  exact ⟨_, p, e, b, w, fun m p e b w' =>
    Nat.le_findGreatest (bound m p e b w').le ⟨p, e, b, w'⟩⟩

end Walks

namespace Line

/-- Distance from the head. -/
def pos : (o : List Bool) → Line o → ℕ
  | [], _ => 0
  | _ :: _, none => 0
  | _ :: o, some i => pos o i + 1

theorem pos_le : ∀ (o : List Bool) (i : Line o), pos o i ≤ o.length
  | [], _ => le_rfl
  | _ :: _, none => Nat.zero_le _
  | _ :: o, some i => Nat.succ_le_succ (pos_le o i)

theorem pos_inj : ∀ (o : List Bool) {i j : Line o}, pos o i = pos o j → i = j
  | [], _, _, _ => rfl
  | _ :: _, none, none, _ => rfl
  | _ :: _, none, some _, h => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, some _, none, h => absurd h (Nat.succ_ne_zero _)
  | _ :: o, some _, some _, h => congrArg some (pos_inj o (Nat.succ.inj h))

theorem pos_surj : ∀ (o : List Bool) (k : ℕ), k ≤ o.length → ∃ i, pos o i = k
  | [], _, h => ⟨(), (Nat.le_zero.1 h).symm⟩
  | _ :: _, 0, _ => ⟨none, rfl⟩
  | _ :: o, k + 1, h => by
    obtain ⟨i, hi⟩ := pos_surj o k (Nat.le_of_succ_le_succ h)
    exact ⟨some i, congrArg Nat.succ hi⟩

theorem pos_head : ∀ o : List Bool, pos o (head o) = 0
  | [] => rfl
  | _ :: _ => rfl

theorem pos_last : ∀ o : List Bool, pos o (last o) = o.length
  | [] => rfl
  | _ :: o => congrArg Nat.succ (pos_last o)

theorem eq_head {o : List Bool} {i : Line o} : i = head o ↔ pos o i = 0 :=
  ⟨fun h => h ▸ pos_head o, fun h => pos_inj o (h.trans (pos_head o).symm)⟩

theorem eq_last {o : List Bool} {i : Line o} : i = last o ↔ pos o i = o.length :=
  ⟨fun h => h ▸ pos_last o, fun h => pos_inj o (h.trans (pos_last o).symm)⟩

/-- The `k`-th entry says how the edge between the positions `k` and `k + 1` points. -/
def Adjacent (o : List Bool) (k l : ℕ) : Prop :=
  (o[k]? = some true ∧ l = k + 1) ∨ (o[l]? = some false ∧ k = l + 1)

theorem edge_iff : ∀ (o : List Bool) (i j : Line o),
    Nonempty (Edge o i j) ↔ Adjacent o (pos o i) (pos o j)
  | [], _, _ => by simp [Edge, Adjacent]
  | b :: o, none, none => by simp [Edge, Adjacent, pos]
  | b :: o, none, some j => by simp [Edge, Adjacent, pos, eq_head]
  | b :: o, some i, none => by simp [Edge, Adjacent, pos, eq_head]
  | b :: o, some i, some j => by simpa [Edge, Adjacent, pos] using edge_iff o i j

instance edge_subsingleton : ∀ (o : List Bool) (i j : Line o), Subsingleton (Edge o i j)
  | [], _, _ => inferInstanceAs (Subsingleton Empty)
  | _ :: _, none, none => inferInstanceAs (Subsingleton Empty)
  | _ :: _, none, some _ => inferInstanceAs (Subsingleton (PLift _))
  | _ :: _, some _, none => inferInstanceAs (Subsingleton (PLift _))
  | _ :: o, some i, some j => edge_subsingleton o i j

theorem step_range (n : ℕ) (b : ℕ → Bool) (k l : ℕ) : Adjacent ((List.range n).map b) k l ↔
    (k < n ∧ b k = true ∧ l = k + 1) ∨ (l < n ∧ b l = false ∧ k = l + 1) := by
  have h (k : ℕ) (d : Bool) : ((List.range n).map b)[k]? = some d ↔ k < n ∧ b k = d := by
    by_cases hk : k < n <;> simp [hk]
  simp only [Adjacent, h, and_assoc]

end Line

theorem closing_iff (c : Bool) (o : List Bool) (i j : Line o) : Cycle.Closing c o i j ↔
    Line.pos o (cond c i j) = o.length ∧ Line.pos o (cond c j i) = 0 := by
  cases c <;> simp [Cycle.Closing, Line.eq_head, Line.eq_last, and_comm]

noncomputable section
open Walks

/-- Types with at most one element agree when both or neither are inhabited. -/
def matchUp {A B : Type} [Subsingleton A] [Subsingleton B] (h : Nonempty A ↔ Nonempty B) :
    A ≃ B where
  toFun a := (h.1 ⟨a⟩).some
  invFun b := (h.2 ⟨b⟩).some
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

section
variable {Q : Type} [Quiver.{0} Q]

/-- The source of an edge for `true`, its target for `false`. -/
def tip (x : Σ i j : Q, i ⟶ j) (b : Bool) : Q := cond b x.1 x.2.1

theorem exists_edge (x : Σ i j : Q, i ⟶ j) {i j : Q} (h : tip x true = i) (h' : tip x false = j) :
    ∃ a : i ⟶ j, x = ⟨i, j, a⟩ := by
  obtain ⟨i, j, a⟩ := x
  subst h h'
  exact ⟨a, rfl⟩

theorem edge_eq {i j : Q} {a a' : i ⟶ j}
    (h : (⟨i, j, a⟩ : Σ i j : Q, i ⟶ j) = ⟨i, j, a'⟩) : a = a' := by
  simpa using h

theorem ValenceTwo.two (h : ValenceTwo Q) : Two (tip (Q := Q)) := by
  intro x a y b z c hy hz
  by_contra no
  push Not at no
  have := h.vertices
  have := h.edges
  have (i j : Q) : Finite (i ⟶ j) :=
    Finite.of_injective (fun a => (⟨i, j, a⟩ : Σ i j : Q, i ⟶ j)) fun _ _ => edge_eq
  let v := tip x a
  let f : Ends Q v → {t : (Σ i j : Q, i ⟶ j) × Bool // tip t.1 t.2 = v} := fun
    | .inl ⟨j, d⟩ => ⟨(⟨v, j, d⟩, true), rfl⟩
    | .inr ⟨j, d⟩ => ⟨(⟨j, v, d⟩, false), rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨⟨⟨i, j, d⟩, s⟩, hs⟩
    cases s
    · change j = v at hs
      subst hs
      exact ⟨.inr ⟨i, d⟩, rfl⟩
    · change i = v at hs
      subst hs
      exact ⟨.inl ⟨j, d⟩, rfl⟩
  have : Finite (Σ j, v ⟶ j) := inferInstance
  have : Finite (Σ j, j ⟶ v) := inferInstance
  have : Finite (Ends Q v) := inferInstance
  have small := (Nat.card_le_card_of_surjective f hf).trans (h.valence v)
  have : Finite {t : (Σ i j : Q, i ⟶ j) × Bool // tip t.1 t.2 = v} := Finite.of_surjective f hf
  have := Fintype.ofFinite {t : (Σ i j : Q, i ⟶ j) × Bool // tip t.1 t.2 = v}
  rw [Nat.card_eq_fintype_card] at small
  refine absurd (Fintype.two_lt_card_iff.2 ⟨⟨(x, a), rfl⟩, ⟨(y, b), hy.symm⟩,
    ⟨(z, c), hz.symm⟩, ?_, ?_, ?_⟩) (not_lt.2 small)
  · exact fun q => no.1 (congrArg (·.1.1) q) (congrArg (·.1.2) q)
  · exact fun q => no.2.1 (congrArg (·.1.1) q) (congrArg (·.1.2) q)
  · exact fun q => no.2.2 (congrArg (·.1.1) q) (congrArg (·.1.2) q)

theorem ValenceTwo.point (h : ValenceTwo Q) [IsEmpty (Σ i j : Q, i ⟶ j)] :
    Nonempty (QuiverIso (Line []) Q) := by
  have := h.nonempty
  have no (i j : Q) : IsEmpty (i ⟶ j) := ⟨fun a => isEmptyElim (⟨i, j, a⟩ : Σ i j : Q, i ⟶ j)⟩
  have : Subsingleton Q := ⟨fun i j => by
    induction h.connected i j with
    | rel i j h => exact h.elim isEmptyElim
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'⟩
  have : Subsingleton (Line []) := inferInstanceAs (Subsingleton Unit)
  have (i j : Line []) : IsEmpty (i ⟶ j) := inferInstanceAs (IsEmpty Empty)
  exact ⟨⟨matchUp ⟨fun _ => inferInstance, fun _ => ⟨()⟩⟩, fun _ _ => Equiv.equivOfIsEmpty _ _⟩⟩

section
variable {n : ℕ} {p : ℕ → Q} {e : ℕ → Σ i j : Q, i ⟶ j} {b : ℕ → Bool}

/-- The vertices of a walk through all of `Q`. -/
def Walks.Walk.vertices (w : Walk tip n p e b) (all : ∀ v, ∃ k ≤ n, p k = v) :
    Line ((List.range n).map b) ≃ Q :=
  Equiv.ofBijective (fun i => p (Line.pos _ i)) (by
    have le (i : Line ((List.range n).map b)) : Line.pos _ i ≤ n := by
      simpa using Line.pos_le _ i
    refine ⟨fun i j h => Line.pos_inj _ (w.inj _ (le i) _ (le j) h), fun v => ?_⟩
    obtain ⟨k, hk, rfl⟩ := all v
    obtain ⟨i, rfl⟩ := Line.pos_surj ((List.range n).map b) k (by simpa using hk)
    exact ⟨i, rfl⟩)

theorem Walks.Walk.step (w : Walk tip n p e b) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    Line.Adjacent ((List.range n).map b) k l ↔
      ∃ m < n, tip (e m) true = p k ∧ tip (e m) false = p l := by
  rw [Line.step_range]
  constructor
  · rintro (⟨h, hb, rfl⟩ | ⟨h, hb, rfl⟩)
    · exact ⟨k, h, by simpa [hb] using w.left k h, by simpa [hb] using w.right k h⟩
    · exact ⟨l, h, by simpa [hb] using w.right l h, by simpa [hb] using w.left l h⟩
  · rintro ⟨m, hm, h, h'⟩
    have a := w.left m hm
    have a' := w.right m hm
    cases hb : b m <;> simp only [hb, Bool.not_true, Bool.not_false] at a a'
    · have := w.inj _ hk _ (by omega) (h.symm.trans a')
      have := w.inj _ hl _ (by omega) (h'.symm.trans a)
      subst_vars
      exact .inr ⟨hm, hb, rfl⟩
    · have := w.inj _ hk _ (by omega) (h.symm.trans a)
      have := w.inj _ hl _ (by omega) (h'.symm.trans a')
      subst_vars
      exact .inl ⟨hm, hb, rfl⟩

/-- The edges of the walk between two given vertices. -/
def Walks.Walk.edges (w : Walk tip n p e b) (all : ∀ v, ∃ k ≤ n, p k = v)
    (i j : Line ((List.range n).map b)) : Line.Edge _ i j ≃
      {a : w.vertices all i ⟶ w.vertices all j // ∃ k < n, (⟨_, _, a⟩ : Σ i j : Q, i ⟶ j) = e k} :=
  have : Subsingleton {a : w.vertices all i ⟶ w.vertices all j //
      ∃ k < n, (⟨_, _, a⟩ : Σ i j : Q, i ⟶ j) = e k} := by
    refine ⟨fun ⟨a, k, hk, h⟩ ⟨a', l, hl, h'⟩ => Subtype.ext (edge_eq (h.trans (.trans ?_ h'.symm)))⟩
    have q (b : Bool) : tip (e k) b = tip (e l) b := by rw [← h, ← h']; rfl
    have q1 := (w.left k hk).symm.trans (q _)
    have q2 := (w.right k hk).symm.trans (q _)
    by_cases hb : b k = b l
    · rw [hb, w.left l hl] at q1
      rw [w.inj _ hk.le _ hl.le q1]
    · have hb : b k = !b l := by cases hb : b k <;> cases hb' : b l <;> simp_all
      rw [hb, w.right l hl] at q1
      rw [hb, Bool.not_not, w.left l hl] at q2
      have := w.inj _ (by omega) _ (by omega) q1
      have := w.inj _ (by omega) _ (by omega) q2
      omega
  matchUp (by
    have le (i : Line ((List.range n).map b)) : Line.pos _ i ≤ n := by
      simpa using Line.pos_le _ i
    rw [Line.edge_iff, w.step (le i) (le j)]
    constructor
    · rintro ⟨m, hm, h, h'⟩
      obtain ⟨a, ha⟩ := exists_edge (e m) h h'
      exact ⟨⟨a, m, hm, ha.symm⟩⟩
    · rintro ⟨a, m, hm, ha⟩
      exact ⟨m, hm, by rw [← ha]; rfl, by rw [← ha]; rfl⟩)

def Walks.Walk.line (w : Walk tip n p e b) (all : ∀ v, ∃ k ≤ n, p k = v)
    (h : ∀ x, ∃ k < n, x = e k) : QuiverIso (Line ((List.range n).map b)) Q where
  vertex := w.vertices all
  edge i j := (w.edges all i j).trans (Equiv.subtypeUnivEquiv fun _ => h _)

theorem Walks.Walk.closing (w : Walk tip n p e b) (two : Two (tip (Q := Q)))
    (all : ∀ v, ∃ k ≤ n, p k = v) {x : Σ i j : Q, i ⟶ j} (hx : ∀ k < n, x ≠ e k) {c : Bool}
    (h : tip x c = p n) (h' : tip x (!c) = p 0) (i j : Line ((List.range n).map b)) :
    Nonempty (PLift (Cycle.Closing c _ i j)) ↔
      Nonempty {a : w.vertices all i ⟶ w.vertices all j //
        ¬ ∃ k < n, (⟨_, _, a⟩ : Σ i j : Q, i ⟶ j) = e k} := by
  have le (i : Line ((List.range n).map b)) : Line.pos _ i ≤ n := by
    simpa using Line.pos_le _ i
  rw [nonempty_plift, closing_iff, List.length_map, List.length_range]
  constructor
  · intro ⟨hl, h0⟩
    have q (d : Bool) : tip x d = w.vertices all (cond d i j) := by
      by_cases hd : d = c
      · subst hd
        exact h.trans (congrArg p hl).symm
      · obtain rfl : d = !c := by cases d <;> cases c <;> simp_all
        have : cond (!c) i j = cond c j i := by cases c <;> rfl
        rw [this]
        exact h'.trans (congrArg p h0).symm
    obtain ⟨a, rfl⟩ := exists_edge x (q true) (q false)
    exact ⟨⟨a, fun ⟨k, hk, ha⟩ => hx k hk ha⟩⟩
  · rintro ⟨a, ha⟩
    have q := w.extra_unique two all hx fun k hk ha' => ha ⟨k, hk, ha'⟩
    rw [q] at h h'
    refine ⟨w.inj _ (le _) _ le_rfl (.trans ?_ h), w.inj _ (le _) _ (Nat.zero_le _) (.trans ?_ h')⟩
    all_goals cases c <;> rfl

open Classical in
def Walks.Walk.cycle (w : Walk tip n p e b) (two : Two (tip (Q := Q)))
    (all : ∀ v, ∃ k ≤ n, p k = v) {x : Σ i j : Q, i ⟶ j} (hx : ∀ k < n, x ≠ e k) {c : Bool}
    (h : tip x c = p n) (h' : tip x (!c) = p 0) :
    QuiverIso (Cycle c ((List.range n).map b)) Q where
  vertex := w.vertices all
  edge i j :=
    have : Subsingleton {a : w.vertices all i ⟶ w.vertices all j //
        ¬ ∃ k < n, (⟨_, _, a⟩ : Σ i j : Q, i ⟶ j) = e k} :=
      ⟨fun ⟨_, ha⟩ ⟨_, ha'⟩ => Subtype.ext (edge_eq (w.extra_unique two all
        (fun k hk q => ha ⟨k, hk, q⟩) fun k hk q => ha' ⟨k, hk, q⟩))⟩
    (Equiv.sumCongr (w.edges all i j) (matchUp (w.closing two all hx h h' i j))).trans
      (Equiv.sumCompl _)

end

/-- A finite connected quiver with at most two edge ends at each vertex is a
line or a cycle, for some choice of orientations. -/
theorem ValenceTwo.classify (h : ValenceTwo Q) :
    (∃ o, Nonempty (QuiverIso (Line o) Q)) ∨ ∃ c o, Nonempty (QuiverIso (Cycle c o) Q) := by
  rcases isEmpty_or_nonempty (Σ i j : Q, i ⟶ j) with _ | _
  · exact .inl ⟨[], h.point⟩
  have := h.vertices
  have := h.nonempty
  obtain ⟨n, p, e, b, w, m⟩ := exists_maximal (tip (Q := Q))
  have all := w.all h.two m fun i j =>
    (h.connected i j).mono fun i j ⟨a⟩ => ⟨⟨i, j, a⟩, rfl, rfl⟩
  by_cases hx : ∀ x, ∃ k < n, x = e k
  · exact .inl ⟨_, ⟨w.line all hx⟩⟩
  · push Not at hx
    obtain ⟨x, hx⟩ := hx
    obtain ⟨c, h1, h2⟩ := w.extra h.two all hx
    exact .inr ⟨c, _, ⟨w.cycle h.two all hx h1 h2⟩⟩

end

section Converse

theorem ValenceTwo.transport {P Q : Type} [Quiver.{0} P] [Quiver.{0} Q] (f : QuiverIso P Q)
    (h : ValenceTwo P) : ValenceTwo Q where
  vertices := have := h.vertices; .of_equiv _ f.vertex
  edges := have := h.edges; .of_equiv _
    (Equiv.sigmaCongr f.vertex fun i => Equiv.sigmaCongr f.vertex fun j => f.edge i j)
  nonempty := h.nonempty.map f.vertex
  connected i j := by
    obtain ⟨i, rfl⟩ := f.vertex.surjective i
    obtain ⟨j, rfl⟩ := f.vertex.surjective j
    induction h.connected i j with
    | rel i j a => exact .rel _ _ (a.map (f.edge i j))
    | refl => exact .refl _
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans _ _ _ h'
  valence i := by
    obtain ⟨i, rfl⟩ := f.vertex.surjective i
    exact (Nat.card_congr (Equiv.sumCongr
      (Equiv.sigmaCongr f.vertex fun j => f.edge i j)
      (Equiv.sigmaCongr f.vertex fun j => f.edge j i))).symm.trans_le (h.valence i)

theorem Line.joined : ∀ (o : List Bool) (i : Line o),
    Relation.EqvGen (fun i j : Line o => Nonempty (i ⟶ j)) i (Line.head o)
  | [], _ => .refl _
  | _ :: _, none => .refl _
  | b :: o, some i => by
    have up : ∀ i j : Line o, Relation.EqvGen (fun i j : Line o => Nonempty (i ⟶ j)) i j →
        Relation.EqvGen (fun i j : Line (b :: o) => Nonempty (i ⟶ j)) (some i) (some j) := by
      intro i j h
      induction h with
      | rel i j a => exact .rel _ _ a
      | refl => exact .refl _
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h h' => exact h.trans _ _ _ h'
    refine (up _ _ (Line.joined o i)).trans _ _ _ ?_
    cases b
    · exact .rel _ _ ⟨PLift.up ⟨rfl, rfl⟩⟩
    · exact (Relation.EqvGen.rel _ _ ⟨PLift.up ⟨rfl, rfl⟩⟩).symm

/-- The side on which an edge end leaves a vertex of a cycle. -/
def Cycle.side (c : Bool) (o : List Bool) (i : Cycle c o) : Ends (Cycle c o) i → Bool
  | .inl ⟨j, .inl _⟩ => decide (Line.pos o j = Line.pos o i + 1)
  | .inl ⟨_, .inr _⟩ => c
  | .inr ⟨j, .inl _⟩ => decide (Line.pos o j = Line.pos o i + 1)
  | .inr ⟨_, .inr _⟩ => !c

theorem Line.next {o : List Bool} {i j k : Line o} (a : Adjacent o (pos o i) (pos o j))
    (d : Adjacent o (pos o i) (pos o k))
    (h : decide (pos o j = pos o i + 1) = decide (pos o k = pos o i + 1)) : j = k := by
  apply pos_inj
  rw [decide_eq_decide] at h
  rcases a with ⟨_, a⟩ | ⟨_, a⟩ <;> rcases d with ⟨_, d⟩ | ⟨_, d⟩ <;> omega

theorem Line.previous {o : List Bool} {i j k : Line o} (a : Adjacent o (pos o j) (pos o i))
    (d : Adjacent o (pos o k) (pos o i))
    (h : decide (pos o j = pos o i + 1) = decide (pos o k = pos o i + 1)) : j = k := by
  apply pos_inj
  rw [decide_eq_decide] at h
  rcases a with ⟨_, a⟩ | ⟨_, a⟩ <;> rcases d with ⟨_, d⟩ | ⟨_, d⟩ <;> omega

theorem Line.opposite {o : List Bool} {i j k : Line o} (a : Adjacent o (pos o i) (pos o j))
    (d : Adjacent o (pos o k) (pos o i)) :
    decide (pos o j = pos o i + 1) ≠ decide (pos o k = pos o i + 1) := by
  rw [Ne, decide_eq_decide]
  rcases a with ⟨x, a⟩ | ⟨x, a⟩ <;> rcases d with ⟨y, d⟩ | ⟨y, d⟩ <;> intro h
  · omega
  · simp [x] at y
  · rw [show pos o j = pos o k by omega, y] at x
    simp at x
  · omega

/-- No edge of the line leaves its end vertices on the outer side. -/
theorem Line.outer {o : List Bool} {i j : Line o} {c : Bool}
    (a : Adjacent o (pos o i) (pos o j) ∨ Adjacent o (pos o j) (pos o i))
    (h : pos o i = cond c o.length 0) : decide (pos o j = pos o i + 1) ≠ c := by
  have le := pos_le o j
  cases c
  · have : pos o i = 0 := h
    have : pos o j = pos o i + 1 := by rcases a with (a | a) | (a | a) <;> omega
    simp [this]
  · have : pos o i = o.length := h
    have : pos o j ≠ pos o i + 1 := by omega
    simp [this]

theorem Cycle.side_inj (c : Bool) (o : List Bool) (i : Cycle c o) :
    Function.Injective (Cycle.side c o i) := by
  have step {i j : Line o} (a : Line.Edge o i j) := (Line.edge_iff o i j).1 ⟨a⟩
  have out {j : Line o} (a : PLift (Closing c o i j)) : Line.pos o i = cond c o.length 0 := by
    have := (closing_iff c o i j).1 a.down
    cases c
    · exact this.2
    · exact this.1
  have into {j : Line o} (a : PLift (Closing c o j i)) : Line.pos o i = cond (!c) o.length 0 := by
    have := (closing_iff c o j i).1 a.down
    cases c
    · exact this.1
    · exact this.2
  have other {j k : Line o} (a : PLift (Closing c o i j)) (d : PLift (Closing c o i k)) :
      j = k := by
    have := a.down
    have := d.down
    cases c <;> simp_all [Closing]
  have other' {j k : Line o} (a : PLift (Closing c o j i)) (d : PLift (Closing c o k i)) :
      j = k := by
    have := a.down
    have := d.down
    cases c <;> simp_all [Closing]
  rintro (⟨j, a | a⟩ | ⟨j, a | a⟩) (⟨k, d | d⟩ | ⟨k, d | d⟩) h <;> simp only [side] at h
  · obtain rfl := Line.next (step a) (step d) h
    rw [(Line.edge_subsingleton o _ _).elim a d]
  · exact absurd h (Line.outer (.inl (step a)) (out d))
  · exact absurd h (Line.opposite (step a) (step d))
  · exact absurd h (Line.outer (.inl (step a)) (into d))
  · exact absurd h.symm (Line.outer (.inl (step d)) (out a))
  · obtain rfl := other a d
    rw [Subsingleton.elim a d]
  · exact absurd h.symm (Line.outer (.inr (step d)) (out a))
  · simp at h
  · exact absurd h.symm (Line.opposite (step d) (step a))
  · exact absurd h (Line.outer (.inr (step a)) (out d))
  · obtain rfl := Line.previous (step a) (step d) h
    rw [(Line.edge_subsingleton o _ _).elim a d]
  · exact absurd h (Line.outer (.inr (step a)) (into d))
  · exact absurd h.symm (Line.outer (.inl (step d)) (into a))
  · simp at h
  · exact absurd h.symm (Line.outer (.inr (step d)) (into a))
  · obtain rfl := other' a d
    rw [Subsingleton.elim a d]

theorem Cycle.valenceTwo (c : Bool) (o : List Bool) : ValenceTwo (Cycle c o) where
  vertices := inferInstance
  edges :=
    have (i j : Line o) : Finite (Line.Edge o i j) := Finite.of_subsingleton
    inferInstanceAs (Finite (Σ i j : Line o, Line.Edge o i j ⊕ PLift (Closing c o i j)))
  nonempty := ⟨Line.head o⟩
  connected i j := by
    have line (i : Line o) := (Line.joined o i).mono
      (p := fun i j : Cycle c o => Nonempty (i ⟶ j)) fun _ _ a => a.map Sum.inl
    exact (line i).trans _ _ _ (line j).symm
  valence i := by
    simpa using Nat.card_le_card_of_injective _ (Cycle.side_inj c o i)

theorem Line.valenceTwo (o : List Bool) : ValenceTwo (Line o) where
  vertices := inferInstance
  edges :=
    have (i j : Line o) : Finite (Line.Edge o i j) := Finite.of_subsingleton
    inferInstanceAs (Finite (Σ i j : Line o, Line.Edge o i j))
  nonempty := ⟨head o⟩
  connected i j := (joined o i).trans _ _ _ (joined o j).symm
  valence i := by
    let f : Ends (Line o) i → Ends (Cycle true o) i :=
      Sum.map (Sigma.map id fun _ => Sum.inl) (Sigma.map id fun _ => Sum.inl)
    have hf : Function.Injective f := Function.Injective.sumMap
      (Function.injective_id.sigma_map fun _ => Sum.inl_injective)
      (Function.injective_id.sigma_map fun _ => Sum.inl_injective)
    simpa using Nat.card_le_card_of_injective _ ((Cycle.side_inj true o i).comp hf)

/-- Lines and cycles are, up to isomorphism, all the finite connected quivers
with at most two edge ends at each vertex. -/
theorem valenceTwo_iff {Q : Type} [Quiver.{0} Q] : ValenceTwo Q ↔
    (∃ o, Nonempty (QuiverIso (Line o) Q)) ∨ ∃ c o, Nonempty (QuiverIso (Cycle c o) Q) := by
  refine ⟨ValenceTwo.classify, ?_⟩
  rintro (⟨o, ⟨f⟩⟩ | ⟨c, o, ⟨f⟩⟩)
  · exact (Line.valenceTwo o).transport f
  · exact (Cycle.valenceTwo c o).transport f

end Converse

#print axioms ValenceTwo.classify
#print axioms valenceTwo_iff
end
end ToposProof.Representations
