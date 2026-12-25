import representation.Classes
import representation.LineQuiver
import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A cycle in the underlying graph gives infinitely many indecomposables
over every field, finite fields included.

Mark some edges so that the ends of each marked edge are already joined by
unmarked edges. Put `Kⁿ⁺¹` at each vertex of one component, the identity on
unmarked edges and the nilpotent shift on marked ones. An endomorphism is then
one matrix commuting with the shift, and such an idempotent is `0` or `1`.
The dimension separates different values of `n`. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits Relation Parallel
open OppRep (zero_iff indecomposable_iff)
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q] {n : ℕ}

namespace Marked
section Shift

def shift (K : Type) [Field K] (n : ℕ) : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun x i := if h : (i : ℕ) < n then x ⟨i + 1, Nat.succ_lt_succ h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : (i : ℕ) < n <;> simp [h]
  map_smul' a x := by
    funext i
    by_cases h : (i : ℕ) < n <;> simp [h]

theorem shift_kernel {x : Fin (n + 1) → K} (h : shift K n x = 0) :
    x = x 0 • Pi.single 0 1 := by
  funext i
  rcases i with ⟨_|i, hi⟩
  · simp
  · have eq : (if h : i < n then x ⟨i + 1, Nat.succ_lt_succ h⟩ else 0) = 0 :=
      congrFun h ⟨i, by omega⟩
    rw [dite_eq_left (Nat.lt_of_succ_lt_succ hi)] at eq
    simp [eq]

theorem shift_single : shift K n (Pi.single 0 1) = 0 := by
  funext i
  simp [shift]

variable {A : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K)}

-- Induct on the length of the support of a vector.
theorem zero_of_single (idem : ∀ x, A (A x) = A x)
    (comm : ∀ x, A (shift K n x) = shift K n (A x))
    (z : A (Pi.single 0 1) = 0) (x : Fin (n + 1) → K) : A x = 0 := by
  suffices h : ∀ (k : ℕ) (x : Fin (n + 1) → K),
      (∀ i : Fin (n + 1), k ≤ (i : ℕ) → x i = 0) → A x = 0 from
    h (n + 1) x fun i hi => absurd i.isLt (Nat.not_lt.mpr hi)
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [show x = 0 from funext fun i => hx i (Nat.zero_le _), map_zero]
  | succ k ih =>
    intro x hx
    have s : A (shift K n x) = 0 := by
      apply ih
      intro i hi
      by_cases h : (i : ℕ) < n
      · exact (dite_eq_left h).trans (hx _ (Nat.succ_le_succ hi))
      · exact dite_eq_right h
    have e := shift_kernel ((comm x).symm.trans s)
    rw [← idem, e, map_smul, z, smul_zero]

theorem idem_shift (idem : ∀ x, A (A x) = A x)
    (comm : ∀ x, A (shift K n x) = shift K n (A x)) :
    (∀ x, A x = 0) ∨ (∀ x, A x = x) := by
  have e := shift_kernel (x := A (Pi.single 0 1)) (by rw [← comm, shift_single, map_zero])
  by_cases z : A (Pi.single 0 1) 0 = 0
  · left
    exact zero_of_single idem comm (by rw [e, z, zero_smul])
  · right
    have one : A (Pi.single 0 1) = Pi.single 0 1 := by
      have h := idem (Pi.single 0 1)
      rw [e, map_smul] at h
      exact smul_right_injective _ z h
    intro x
    have h := zero_of_single (A := LinearMap.id - A)
      (fun x => by simp [idem]) (fun x => by simp [comm]) (by simp [one]) x
    exact (sub_eq_zero.mp h).symm

end Shift

/-- Two vertices joined by an unmarked edge. -/
def Plain (mark : ∀ ⦃i j : Q⦄, (i ⟶ j) → Prop) (i j : Q) : Prop := ∃ a : i ⟶ j, ¬ mark a

section Block
variable {mark : ∀ ⦃i j : Q⦄, (i ⟶ j) → Prop}
  (closed : ∀ ⦃i j : Q⦄ (a : i ⟶ j), mark a → EqvGen (Plain mark) i j) (r : Q)

include closed in
theorem joined {i j : Q} (a : i ⟶ j) : EqvGen (Plain mark) i j := by
  by_cases h : mark a
  · exact closed a h
  · exact .rel _ _ ⟨a, h⟩

open Classical in
def label (K : Type) [Field K] (n : ℕ) {i j : Q} (a : i ⟶ j) :
    (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K) := if mark a then shift K n else LinearMap.id

/-- The space `Kⁿ⁺¹` on the component of `r`, and zero elsewhere. -/
def block (K : Type) [Field K] (n : ℕ) : OppRep K Q where
  V i := PLift (EqvGen (Plain mark) r i) → Fin (n + 1) → K
  group _ := inferInstance
  action _ := inferInstance
  arrow a := LinearMap.pi fun h =>
    (label (mark := mark) K n a).comp (LinearMap.proj ⟨h.down.trans _ _ _ (joined closed a)⟩)

theorem block_finite : VertexFinite (block closed r K n) := fun i =>
  inferInstanceAs (Module.Finite K (PLift (EqvGen (Plain mark) r i) → Fin (n + 1) → K))

variable {closed r}

/-- The matrix of an endomorphism at a vertex of the component. -/
def act (f : block closed r K n ⟶ block closed r K n) (i : Q) (h : EqvGen (Plain mark) r i)
    (x : Fin (n + 1) → K) : Fin (n + 1) → K := f.app i (fun _ => x) ⟨h⟩

theorem act_edge (f : block closed r K n ⟶ block closed r K n) {i j : Q} (a : i ⟶ j)
    (hi : EqvGen (Plain mark) r i) (hj : EqvGen (Plain mark) r j) (x : Fin (n + 1) → K) :
    act f i hi (label (mark := mark) K n a x) = label (mark := mark) K n a (act f j hj x) :=
  congrFun (f.commute a (fun _ => x)) ⟨hi⟩

theorem act_same (f : block closed r K n ⟶ block closed r K n) {i j : Q}
    (p : EqvGen (Plain mark) i j) :
    ∀ hi hj, act f i hi = act f j hj := by
  induction p with
  | rel i j h =>
    obtain ⟨a, h⟩ := h
    intro hi hj
    funext x
    simpa [label, h] using act_edge f a hi hj x
  | refl => exact fun _ _ => rfl
  | symm _ _ _ ih => exact fun hi hj => (ih hj hi).symm
  | trans _ _ _ p _ ih ih' =>
    exact fun hi hj => (ih hi (hi.trans _ _ _ p)).trans (ih' _ hj)

theorem block_indec {i j : Q} (a : i ⟶ j) (ha : mark a) :
    Indecomposable (block closed i K n) := by
  apply indecomposable_iff.mpr
  have hi : EqvGen (Plain mark) i i := .refl i
  refine ⟨fun e => one_ne_zero (α := K) (congrFun (congrFun
    ((zero_iff _).mp e i (fun _ _ => (1 : K))) ⟨hi⟩) 0), fun f e => ?_⟩
  let A : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K) :=
    (LinearMap.proj ⟨hi⟩).comp ((f.app i).comp (LinearMap.pi fun _ => LinearMap.id))
  have same (k : Q) (x : PLift (EqvGen (Plain mark) i k) → Fin (n + 1) → K)
      (h : PLift (EqvGen (Plain mark) i k)) :
      f.app k x h = A (x h) := by
    have e : (fun _ => x h) = x := funext fun _ => congrArg x (Subsingleton.elim _ _)
    exact (congrArg (fun y => f.app k y h) e).symm.trans
      (congrFun (act_same f (h.down.symm _ _) h.down hi) (x h))
  have idem (x) : A (A x) = A x := by
    have h := congrFun (OppRep.Hom.at_eq e i (fun _ => x)) ⟨hi⟩
    exact (same i (f.app i (fun _ => x)) ⟨hi⟩).symm.trans h
  have comm (x) : A (shift K n x) = shift K n (A x) := by
    have h := act_edge f a hi (closed a ha) x
    rw [act_same f ((closed a ha).symm _ _) _ hi] at h
    rw [label, ite_eq_left ha] at h
    exact h
  rcases idem_shift idem comm with z|o
  · left
    exact OppRep.Hom.ext fun k x => funext fun h => (same k x h).trans (z _)
  · right
    exact OppRep.Hom.ext fun k x => funext fun h => (same k x h).trans (o _)

theorem block_dimension {m : ℕ} (d : block closed r K m ≅ block closed r K n) : m = n := by
  have hr : EqvGen (Plain mark) r r := .refl r
  let u : (block closed r K m).V r ≃ₗ[K] (block closed r K n).V r :=
    LinearEquiv.ofLinearMap (d.hom.app r) (d.inv.app r)
      (LinearMap.ext (OppRep.Hom.at_eq d.inv_hom_id r))
      (LinearMap.ext (OppRep.Hom.at_eq d.hom_inv_id r))
  let _ : Unique (PLift (EqvGen (Plain mark) r r)) := ⟨⟨⟨hr⟩⟩, fun _ => rfl⟩
  have h := (((LinearEquiv.funUnique _ K (Fin (m + 1) → K)).symm.trans u).trans
    (LinearEquiv.funUnique (PLift (EqvGen (Plain mark) r r)) K (Fin (n + 1) → K))).finrank_eq
  simpa using h

end Block
end Marked
open Marked

/-- Suppose the ends of every marked edge are joined by unmarked edges, and
there is a marked edge. Neither the quiver nor the field need be finite, and
the quiver need not be connected. -/
theorem marked_infinite (K : Type) [Field K] (mark : ∀ ⦃i j : Q⦄, (i ⟶ j) → Prop)
    (closed : ∀ ⦃i j : Q⦄ (a : i ⟶ j), mark a → EqvGen (Plain mark) i j)
    {i j : Q} (a : i ⟶ j) (ha : mark a) : Infinite (Classes K Q) := by
  let c (n : ℕ) : Classes K Q :=
    Quotient.mk _ (realizeFinite (block closed i K n) (block_finite closed i) (block_indec a ha))
  refine Infinite.of_injective c fun m n h => ?_
  have d : Nonempty (realize (block closed i K m) ≅ realize (block closed i K n)) :=
    Quotient.exact h
  obtain ⟨k⟩ := (diagram_iso _ _).mp d
  exact block_dimension (((quiverEquivalence K _).counitIso.app _).symm ≪≫ k)

/-- An edge whose ends remain joined after its removal lies on a cycle of the
underlying graph. A loop and either of two parallel edges are examples. -/
theorem edge_infinite (K : Type) [Field K] {i j : Q} (a : i ⟶ j)
    (h : EqvGen (fun k l => ∃ b : k ⟶ l,
      (⟨k, l, b⟩ : Σ k l : Q, k ⟶ l) ≠ ⟨i, j, a⟩) i j) : Infinite (Classes K Q) := by
  refine marked_infinite K (fun k l b => (⟨k, l, b⟩ : Σ k l : Q, k ⟶ l) = ⟨i, j, a⟩) ?_ a rfl
  intro k l b e
  cases e
  exact h

theorem Line.connected : ∀ (o : List Bool) (i : Line o),
    EqvGen (fun i j : Line o => Nonempty (i ⟶ j)) (Line.head o) i
  | [], _ => .refl _
  | _ :: _, none => .refl _
  | b :: o, some i => by
    have lift {j k : Line o} (p : EqvGen (fun i j : Line o => Nonempty (i ⟶ j)) j k) :
        EqvGen (fun i j : Line (b :: o) => Nonempty (i ⟶ j)) (some j) (some k) := by
      induction p with
      | rel _ _ h => exact .rel _ _ h
      | refl => exact .refl _
      | symm _ _ _ ih => exact ih.symm _ _
      | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
    refine .trans _ _ _ ?_ (lift (Line.connected o i))
    cases b
    · exact .symm _ _ (.rel _ _ ⟨PLift.up ⟨rfl, rfl⟩⟩)
    · exact .rel _ _ ⟨PLift.up ⟨rfl, rfl⟩⟩

/-- Two parallel edges, over every field. -/
theorem parallel_infinite (K : Type) [Field K] : Infinite (Classes K (Vertex Bool)) :=
  edge_infinite K (Parallel.edge true) (.rel _ _ ⟨Parallel.edge false, fun h => by cases h⟩)

/-- Every orientation of a cycle has infinitely many classes. The list `[]`
gives the loop, and a list of length one gives two edges between two vertices. -/
theorem cycle_infinite (K : Type) [Field K] (c : Bool) (o : List Bool) :
    Infinite (Classes K (Cycle c o)) := by
  let mark ⦃i j : Cycle c o⦄ (a : i ⟶ j) : Prop := Sum.isRight (α := Line.Edge o i j) a
  have join (i j : Cycle c o) : EqvGen (Plain mark) i j := by
    have h (i : Line o) : EqvGen (Plain mark) (Line.head o : Cycle c o) i :=
      (Line.connected o i).mono fun _ _ ⟨a⟩ => ⟨Sum.inl a, by simp [mark]⟩
    exact ((h i).symm _ _).trans _ _ _ (h j)
  cases c
  · exact marked_infinite K mark (fun i j _ _ => join i j)
      (i := Line.head o) (j := Line.last o) (Sum.inr ⟨rfl, rfl⟩) rfl
  · exact marked_infinite K mark (fun i j _ _ => join i j)
      (i := Line.last o) (j := Line.head o) (Sum.inr ⟨rfl, rfl⟩) rfl

#print axioms marked_infinite
#print axioms edge_infinite
#print axioms parallel_infinite
#print axioms cycle_infinite
end
end ToposProof.Representations
