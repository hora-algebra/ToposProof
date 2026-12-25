import representation.DynkinClassify
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! The simply laced Dynkin diagrams as the solution of a positivity problem.

`Tripod p q r` has a centre and three arms with p - 1, q - 1 and r - 1 further
vertices. A connected quiver has a positive Tits form exactly when its underlying
graph is a tripod with 1/p + 1/q + 1/r > 1, and these are the graphs
A n = (n, 1, 1), D n = (2, 2, n - 2) and E n = (2, 3, n - 3) for n = 6, 7, 8.

The last theorem states the same with the Cartan matrices of mathlib. The matrix
of a quiver has the entry 2 on the diagonal, minus the number of edges between
the two vertices, a loop being counted twice. -/
namespace ToposProof.Representations
open Finset

/-- A centre and three arms of lengths p, q and r, the centre being counted in
each of them. -/
abbrev Tripod (p q r : ℕ) : Type := Arms ![p - 1, q - 1, r - 1]

namespace Dynkin

abbrev A (n : ℕ) : Type := Tripod n 1 1
abbrev D (n : ℕ) : Type := Tripod 2 2 (n - 2)
abbrev E (n : ℕ) : Type := Tripod 2 3 (n - 3)

/-- The underlying graph of `Q` is one of A n for n ≥ 1, D n for n ≥ 4, E₆, E₇
and E₈. -/
def IsDynkin (Q : Type) [Quiver.{0} Q] : Prop :=
  (∃ n, 1 ≤ n ∧ Nonempty (GraphIso (A n) Q)) ∨ (∃ n, 4 ≤ n ∧ Nonempty (GraphIso (D n) Q)) ∨
    Nonempty (GraphIso (E 6) Q) ∨ Nonempty (GraphIso (E 7) Q) ∨ Nonempty (GraphIso (E 8) Q)

theorem card_arms (a : Fin 3 → ℕ) : Fintype.card (Arms a) = a 0 + a 1 + a 2 + 1 := by
  refine Fintype.card_option.trans ?_
  simp [Fin.sum_univ_three]

/-- The shapes are connected. -/
theorem connected {a : Fin 3 → ℕ} (x y : Arms a) :
    Relation.EqvGen (fun x y : Arms a => Nonempty (x ⟶ y)) x y := by
  have h (x : Arms a) : Relation.EqvGen (fun x y : Arms a => Nonempty (x ⟶ y)) x none := by
    rcases x with _ | ⟨i, k, hk⟩
    · exact .refl _
    induction k with
    | zero => exact .rel _ _ ⟨⟨i, 0, hk⟩, rfl, rfl⟩
    | succ k ih =>
      exact (Relation.EqvGen.rel _ _ ⟨⟨i, k + 1, hk⟩, rfl, rfl⟩).trans _ _ _
        (ih (Nat.lt_of_succ_lt hk))
  exact (h x).trans _ _ _ (h y).symm

theorem tripod_positive {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (h : Arms.Large p q r) : TitsPositive (Tripod p q r) := by
  refine Arms.positive ?_
  change Arms.Large (p - 1 + 1) (q - 1 + 1) (r - 1 + 1)
  rwa [Nat.sub_add_cancel hp, Nat.sub_add_cancel hq, Nat.sub_add_cancel hr]

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- Positivity leaves only the simply laced Dynkin diagrams. -/
theorem dynkin_of_positive [Nonempty Q]
    (conn : ∀ i j : Q, Relation.EqvGen (fun i j => Nonempty (i ⟶ j)) i j)
    (pos : TitsPositive Q) : IsDynkin Q := by
  obtain ⟨a, ⟨f⟩, h⟩ := exists_arms conn pos
  have vec (b : Fin 3 → ℕ) : b = ![b 0, b 1, b 2] := by
    funext i; fin_cases i <;> rfl
  rcases h with ⟨h1, h2⟩ | h
  · refine .inl ⟨a 0 + 1, by omega, ?_⟩
    rw [vec a, h1, h2] at f
    exact ⟨f⟩
  · have g := (Arms.permute (a := a) (Tuple.sort a)).trans f
    have mono := Tuple.monotone_sort a
    have h (i) : 0 < (a ∘ Tuple.sort a) i := h _
    generalize a ∘ Tuple.sort a = b at g mono h
    have p : TitsPositive (Arms b) := pos.transport g.symm
    have h0 := h 0
    have m1 : b 0 ≤ b 1 := mono (by decide)
    have m2 : b 1 ≤ b 2 := mono (by decide)
    have six : b 0 < 2 := by
      by_contra c
      exact Arms.not_positive_six (by omega) (by omega) (by omega) p
    have seven : b 1 < 3 := by
      by_contra c
      exact Arms.not_positive_seven h0 (by omega) (by omega) p
    have eight : b 1 < 2 ∨ b 2 < 5 := by
      by_contra c
      exact Arms.not_positive_eight h0 (by omega) (by omega) p
    rw [vec b, show b 0 = 1 by omega] at g
    by_cases k : b 1 = 1
    · refine .inr (.inl ⟨b 2 + 3, by omega, ?_⟩)
      rw [k] at g
      exact ⟨g⟩
    · rw [show b 1 = 2 by omega] at g
      have : b 2 = 2 ∨ b 2 = 3 ∨ b 2 = 4 := by omega
      rcases this with e | e | e <;> rw [e] at g
      · exact .inr (.inr (.inl ⟨g⟩))
      · exact .inr (.inr (.inr (.inl ⟨g⟩)))
      · exact .inr (.inr (.inr (.inr ⟨g⟩)))

omit [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] in
theorem tripod_of_dynkin (h : IsDynkin Q) : ∃ p q r, 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧
    Arms.Large p q r ∧ Nonempty (GraphIso (Tripod p q r) Q) := by
  rcases h with ⟨n, hn, f⟩ | ⟨n, hn, f⟩ | f | f | f
  · exact ⟨n, 1, 1, hn, le_rfl, le_rfl, by unfold Arms.Large; omega, f⟩
  · exact ⟨2, 2, n - 2, by decide, by decide, by omega, by unfold Arms.Large; omega, f⟩
  · exact ⟨2, 3, 3, by decide, by decide, by decide, by unfold Arms.Large; decide, f⟩
  · exact ⟨2, 3, 4, by decide, by decide, by decide, by unfold Arms.Large; decide, f⟩
  · exact ⟨2, 3, 5, by decide, by decide, by decide, by unfold Arms.Large; decide, f⟩

/-- A connected quiver has a positive Tits form if and only if its underlying
graph is A n, D n, E₆, E₇ or E₈. -/
theorem titsPositive_iff_dynkin [Nonempty Q]
    (conn : ∀ i j : Q, Relation.EqvGen (fun i j => Nonempty (i ⟶ j)) i j) :
    (∀ d : Q → ℕ, d ≠ 0 → 0 < Tits.tits (edges Q) (Tits.cast d)) ↔ IsDynkin Q :=
  ⟨dynkin_of_positive conn, fun h => by
    obtain ⟨_, _, _, hp, hq, hr, l, ⟨f⟩⟩ := tripod_of_dynkin h
    exact (tripod_positive hp hq hr l).transport f⟩

/-- The same with the arms p, q, r and the inequality 1/p + 1/q + 1/r > 1. -/
theorem titsPositive_iff_tripod [Nonempty Q]
    (conn : ∀ i j : Q, Relation.EqvGen (fun i j => Nonempty (i ⟶ j)) i j) :
    (∀ d : Q → ℕ, d ≠ 0 → 0 < Tits.tits (edges Q) (Tits.cast d)) ↔
      ∃ p q r, 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧ p * q * r < q * r + p * r + p * q ∧
        Nonempty (GraphIso (Tripod p q r) Q) :=
  ⟨fun h => tripod_of_dynkin (dynkin_of_positive conn h), fun ⟨_, _, _, hp, hq, hr, l, ⟨f⟩⟩ =>
    (tripod_positive hp hq hr l).transport f⟩

/-! ### Cartan matrices -/

/-- The symmetric matrix of the Tits form. -/
noncomputable def cartan (Q : Type) [Quiver.{0} Q] [DecidableEq Q] : Matrix Q Q ℤ :=
  .of fun i j => (if i = j then 2 else 0) - edges Q i j - edges Q j i

section Cartan
variable [DecidableEq Q]

omit [∀ i j : Q, Finite (i ⟶ j)] in
theorem tits_cartan (x : Q → ℤ) :
    2 * Tits.tits (edges Q) x = ∑ i, ∑ j, cartan Q i j * (x i * x j) := by
  have h : ∑ i, ∑ j, (edges Q j i : ℤ) * (x i * x j) =
      ∑ i, ∑ j, (edges Q i j : ℤ) * (x i * x j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (x j)]
  simp only [cartan, Matrix.of_apply, sub_mul, sum_sub_distrib, h, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, ← mul_sum, Tits.tits, Tits.euler]
  ring

omit [∀ i j : Q, Finite (i ⟶ j)] in
theorem cartan_apply (i j : Q) : cartan Q i j =
    Tits.tits (edges Q) (Pi.single i 1 + Pi.single j 1) - Tits.tits (edges Q) (Pi.single i 1) -
      Tits.tits (edges Q) (Pi.single j 1) := by
  have h (i j : Q) : Tits.euler (edges Q) (Pi.single i 1) (Pi.single j 1) =
      (if i = j then 1 else 0) - edges Q i j := by
    simp [Tits.euler, Pi.single_apply, eq_comm]
  rw [Tits.tits_add, h, h, cartan, Matrix.of_apply]
  by_cases q : i = j
  · subst q; simp; ring
  · simp [q, Ne.symm q]; ring

theorem cartan_iso {P : Type} [Quiver.{0} P] [Fintype P] [DecidableEq P] (f : GraphIso P Q) :
    cartan P = (cartan Q).submatrix f.vertex f.vertex := by
  ext i j
  have h (i : P) : (Pi.single i 1 : P → ℤ) = Pi.single (f.vertex i) 1 ∘ f.vertex := by
    funext k
    simp [Pi.single_apply]
  rw [Matrix.submatrix_apply, cartan_apply, cartan_apply, h, h, ← f.tits, ← f.tits, ← f.tits]
  rfl

end Cartan

section Matrices
variable {a : Fin 3 → ℕ}

abbrev centre : Arms a := none
abbrev vertex (i : Fin 3) (k : ℕ) (hk : k < a i) : Arms a := some ⟨i, k, hk⟩

theorem edges_centre (x : Arms a) : edges (Arms a) x centre = 0 := by
  have : IsEmpty (centre ⟶ x) := ⟨fun ⟨_, h, _⟩ => nomatch h⟩
  exact Nat.card_of_isEmpty

open Classical in
theorem edges_vertex (x : Arms a) (i : Fin 3) (k : ℕ) (hk : k < a i) :
    edges (Arms a) x (vertex i k hk) = if x = Arms.parent ⟨i, k, hk⟩ then 1 else 0 := by
  split_ifs with h
  · have : Unique (vertex i k hk ⟶ x) :=
      ⟨⟨⟨_, rfl, h⟩⟩, fun ⟨_, h, _⟩ => Subtype.ext (Option.some.inj h).symm⟩
    exact Nat.card_unique
  · have : IsEmpty (vertex i k hk ⟶ x) :=
      ⟨fun ⟨_, k, l⟩ => h (l.trans (congrArg _ (Option.some.inj k).symm))⟩
    exact Nat.card_of_isEmpty

theorem vertex_eq (i j : Fin 3) (k l : ℕ) (hk : k < a i) (hl : l < a j) :
    vertex i k hk = vertex j l hl ↔ i = j ∧ k = l := by
  constructor
  · intro h
    have h := Option.some.inj h
    exact ⟨congrArg Sigma.fst h, congrArg (fun x => x.2.val) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem centre_parent (i : Fin 3) (k : ℕ) (hk : k < a i) :
    centre = Arms.parent ⟨i, k, hk⟩ ↔ k = 0 := by
  cases k with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

theorem vertex_parent (i j : Fin 3) (k l : ℕ) (hk : k < a i) (hl : l < a j) :
    vertex i k hk = Arms.parent ⟨j, l, hl⟩ ↔ i = j ∧ k + 1 = l := by
  cases l with
  | zero => exact ⟨fun h => (nomatch h), fun h => (nomatch h.2)⟩
  | succ l => exact (vertex_eq i j k l hk (Nat.lt_of_succ_lt hl)).trans (by omega)

theorem cartan_def (x y : Arms a) : cartan (Arms a) x y =
    (if x = y then 2 else 0) - edges (Arms a) x y - edges (Arms a) y x := rfl

/-- The entries of the matrix on the arms. -/
theorem cartan_arms (M : ℕ → ℕ → ℤ) (p : Arms a → ℕ) (diag : M (p centre) (p centre) = 2)
    (left : ∀ i k hk, M (p centre) (p (vertex i k hk)) = if k = 0 then -1 else 0)
    (right : ∀ i k hk, M (p (vertex i k hk)) (p centre) = if k = 0 then -1 else 0)
    (rest : ∀ i k hk j l hl, M (p (vertex i k hk)) (p (vertex j l hl)) =
      if i = j then (if k = l then 2 else if k + 1 = l ∨ l + 1 = k then -1 else 0) else 0)
    (x y : Arms a) : cartan (Arms a) x y = M (p x) (p y) := by
  have split (x : Arms a) : x = centre ∨ ∃ i k hk, x = vertex i k hk := by
    rcases x with _ | ⟨i, k, hk⟩
    · exact .inl rfl
    · exact .inr ⟨i, k, hk, rfl⟩
  have apart (i k hk) : (centre : Arms a) ≠ vertex i k hk := fun h => nomatch h
  rcases split x with rfl | ⟨i, k, hk, rfl⟩ <;> rcases split y with rfl | ⟨j, l, hl, rfl⟩
  · rw [diag, cartan_def, edges_centre, ite_eq_left rfl]; rfl
  · rw [left, cartan_def, edges_centre, edges_vertex, ite_eq_right (apart _ _ _)]
    simp only [centre_parent]
    split_ifs <;> rfl
  · rw [right, cartan_def, edges_centre, edges_vertex, ite_eq_right (apart _ _ _).symm]
    simp only [centre_parent]
    split_ifs <;> rfl
  · rw [rest, cartan_def, edges_vertex, edges_vertex]
    simp only [vertex_eq, vertex_parent]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- A numbering of the vertices that identifies the matrix with a given one. -/
theorem cartan_fin {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ) (M : ℕ → ℕ → ℤ)
    (hN : ∀ i j, N i j = M i j) (p : Arms a → ℕ) (lt : ∀ x, p x < n)
    (card : a 0 + a 1 + a 2 + 1 = n)
    (diag : M (p centre) (p centre) = 2)
    (left : ∀ i k hk, M (p centre) (p (vertex i k hk)) = if k = 0 then -1 else 0)
    (right : ∀ i k hk, M (p (vertex i k hk)) (p centre) = if k = 0 then -1 else 0)
    (rest : ∀ i k hk j l hl, M (p (vertex i k hk)) (p (vertex j l hl)) =
      if i = j then (if k = l then 2 else if k + 1 = l ∨ l + 1 = k then -1 else 0) else 0) :
    ∃ e : Arms a ≃ Fin n, cartan (Arms a) = N.submatrix e e := by
  have h := cartan_arms M p diag left right rest
  have loop (x : Arms a) : edges (Arms a) x x = 0 := by
    have : IsEmpty (x ⟶ x) := ⟨fun ⟨⟨i, k, hk⟩, q, r⟩ => by
      have := (vertex_parent i i k k hk hk).1 (q.symm.trans r)
      omega⟩
    exact Nat.card_of_isEmpty
  have inj : Function.Injective fun x => (⟨p x, lt x⟩ : Fin n) := by
    intro x y q
    have q : p x = p y := congrArg Fin.val q
    have e := (h x y).trans ((congrArg (M (p x)) q).symm.trans (h x x).symm)
    rw [cartan_def, cartan_def, loop, ite_eq_left rfl] at e
    by_contra ne
    rw [ite_eq_right ne] at e
    omega
  have bij := (Fintype.bijective_iff_injective_and_card _).2
    ⟨inj, by rw [card_arms, card, Fintype.card_fin]⟩
  refine ⟨.ofBijective _ bij, ?_⟩
  ext x y
  rw [h, Matrix.submatrix_apply, hN]
  rfl

theorem cartan_A {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : A n ≃ Fin n, cartan (A n) = (CartanMatrix.A n).submatrix e e := by
  let p : A n → ℕ
    | none => 0
    | some v => v.2 + 1
  refine cartan_fin _ (fun x y => if x = y then 2 else if x + 1 = y ∨ y + 1 = x then -1 else 0)
    (fun i j => by simp [CartanMatrix.A, Fin.ext_iff]) p ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_ | ⟨i, k, hk⟩)
    · change 0 < n; omega
    · change k + 1 < n
      fin_cases i <;> simp at hk
      omega
  · simp; omega
  · rfl
  · intro i k hk
    fin_cases i <;> simp at hk; simp [p]
  · intro i k hk
    fin_cases i <;> simp at hk; simp [p]
  · intro i k hk j l hl
    simp only [p]
    fin_cases i <;> fin_cases j <;> simp at hk hl ⊢

theorem cartan_D {n : ℕ} (hn : 4 ≤ n) :
    ∃ e : D n ≃ Fin n, cartan (D n) = (CartanMatrix.D n).submatrix e e := by
  let p : D n → ℕ
    | none => n - 3
    | some ⟨i, k, _⟩ => ![n - 2, n - 1, n - 4 - k] i
  refine cartan_fin _ (fun i j => if i = j then 2
    else if n ≤ 2 then 0
    else if i + 1 = j ∧ j + 2 < n then -1
    else if j + 1 = i ∧ i + 2 < n then -1
    else if i + 3 = n ∧ (j + 2 = n ∨ j + 1 = n) then -1
    else if j + 3 = n ∧ (i + 2 = n ∨ i + 1 = n) then -1
    else 0)
    (fun i j => by simp [CartanMatrix.D, Fin.ext_iff]) p ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_ | ⟨i, k, hk⟩)
    · change n - 3 < n; omega
    · fin_cases i <;> simp [p] <;> omega
  · simp; omega
  · simp
  · intro i k hk
    fin_cases i <;> simp at hk <;> simp [p] <;> split_ifs <;> omega
  · intro i k hk
    fin_cases i <;> simp at hk <;> simp [p] <;> split_ifs <;> omega
  · intro i k hk j l hl
    fin_cases i <;> fin_cases j <;> simp at hk hl <;> simp [p] <;> split_ifs <;>
      omega

theorem cartan_E {n : ℕ} (hn : 4 ≤ n) :
    ∃ e : E n ≃ Fin n, cartan (E n) = (CartanMatrix.E n).submatrix e e := by
  let p : E n → ℕ
    | none => 3
    | some ⟨i, k, _⟩ => ![1, 2 - 2 * k, 4 + k] i
  refine cartan_fin _ (fun i j => if i = j then 2
    else if (i = 0 ∧ j = 2) ∨ (j = 0 ∧ i = 2) ∨ (i = 1 ∧ j = 3) ∨ (j = 1 ∧ i = 3) ∨
      (2 ≤ i ∧ i + 1 = j) ∨ (2 ≤ j ∧ j + 1 = i) then -1 else 0)
    (fun i j => by simp only [CartanMatrix.E, Matrix.of_apply, Fin.ext_iff]) p ?_ ?_
    ?_ ?_ ?_ ?_
  · rintro (_ | ⟨i, k, hk⟩)
    · change 3 < n; omega
    · fin_cases i <;> simp at hk <;> simp [p] <;> omega
  · simp; omega
  · simp
  · intro i k hk
    fin_cases i <;> simp at hk <;> simp [p] <;> try split_ifs
    all_goals omega
  · intro i k hk
    fin_cases i <;> simp at hk <;> simp [p] <;> try split_ifs
    all_goals omega
  · intro i k hk j l hl
    fin_cases i <;> fin_cases j <;> simp at hk hl <;> simp [p] <;> split_ifs <;>
      first | rfl | omega

end Matrices

omit [∀ i j : Q, Finite (i ⟶ j)] in
/-- The Cartan matrix determines whether the form is positive. -/
theorem positive_of_cartan [DecidableEq Q] {P : Type} [Quiver.{0} P] [Fintype P] [DecidableEq P]
    {n : ℕ} {N : Matrix (Fin n) (Fin n) ℤ} {e : P ≃ Fin n} (he : cartan P = N.submatrix e e)
    {f : Q ≃ Fin n} (hf : cartan Q = N.submatrix f f) (pos : TitsPositive P) :
    TitsPositive Q := by
  intro d nz
  let g : P ≃ Q := e.trans f.symm
  have h : 2 * Tits.tits (edges Q) (Tits.cast d) =
      2 * Tits.tits (edges P) (Tits.cast (d ∘ g)) := by
    rw [tits_cartan, tits_cartan, ← g.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    rw [← g.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    rw [he, hf]
    simp [g, Tits.cast]
  have := pos (d ∘ g) fun z => nz (funext fun i => by simpa using congrFun z (g.symm i))
  linarith

/-- A connected quiver has a positive Tits form if and only if its Cartan
matrix is, up to a numbering of the vertices, that of A n, D n, E₆, E₇ or E₈. -/
theorem titsPositive_iff_cartan [Nonempty Q] [DecidableEq Q]
    (conn : ∀ i j : Q, Relation.EqvGen (fun i j => Nonempty (i ⟶ j)) i j) :
    (∀ d : Q → ℕ, d ≠ 0 → 0 < Tits.tits (edges Q) (Tits.cast d)) ↔
      (∃ n, 1 ≤ n ∧ ∃ e : Q ≃ Fin n, cartan Q = (CartanMatrix.A n).submatrix e e) ∨
      (∃ n, 4 ≤ n ∧ ∃ e : Q ≃ Fin n, cartan Q = (CartanMatrix.D n).submatrix e e) ∨
      (∃ e : Q ≃ Fin 6, cartan Q = (CartanMatrix.E 6).submatrix e e) ∨
      (∃ e : Q ≃ Fin 7, cartan Q = (CartanMatrix.E 7).submatrix e e) ∨
      ∃ e : Q ≃ Fin 8, cartan Q = (CartanMatrix.E 8).submatrix e e := by
  have move {a : Fin 3 → ℕ} {n : ℕ} {N : Matrix (Fin n) (Fin n) ℤ}
      (h : ∃ e : Arms a ≃ Fin n, cartan (Arms a) = N.submatrix e e)
      (f : Nonempty (GraphIso (Arms a) Q)) : ∃ e : Q ≃ Fin n, cartan Q = N.submatrix e e := by
    obtain ⟨e, he⟩ := h
    obtain ⟨f⟩ := f
    exact ⟨f.symm.vertex.trans e, by rw [cartan_iso f.symm, he]; rfl⟩
  have back {P : Type} [Quiver.{0} P] [Fintype P] [DecidableEq P] [∀ i j : P, Finite (i ⟶ j)]
      {n : ℕ} {N : Matrix (Fin n) (Fin n) ℤ} (d : IsDynkin P)
      (h : ∃ e : P ≃ Fin n, cartan P = N.submatrix e e)
      (f : ∃ e : Q ≃ Fin n, cartan Q = N.submatrix e e) : TitsPositive Q := by
    obtain ⟨e, he⟩ := h
    obtain ⟨f, hf⟩ := f
    obtain ⟨_, _, _, hp, hq, hr, l, ⟨g⟩⟩ := tripod_of_dynkin d
    exact positive_of_cartan he hf ((tripod_positive hp hq hr l).transport g)
  rw [titsPositive_iff_dynkin conn]
  refine ⟨?_, fun h => dynkin_of_positive conn ?_⟩
  · rintro (⟨n, hn, f⟩ | ⟨n, hn, f⟩ | f | f | f)
    · exact .inl ⟨n, hn, move (cartan_A hn) f⟩
    · exact .inr (.inl ⟨n, hn, move (cartan_D hn) f⟩)
    · exact .inr (.inr (.inl (move (cartan_E (by decide)) f)))
    · exact .inr (.inr (.inr (.inl (move (cartan_E (by decide)) f))))
    · exact .inr (.inr (.inr (.inr (move (cartan_E (by decide)) f))))
  · rcases h with ⟨n, hn, f⟩ | ⟨n, hn, f⟩ | f | f | f
    · exact back (.inl ⟨n, hn, ⟨.refl _⟩⟩) (cartan_A hn) f
    · exact back (.inr (.inl ⟨n, hn, ⟨.refl _⟩⟩)) (cartan_D hn) f
    · exact back (.inr (.inr (.inl ⟨.refl _⟩))) (cartan_E (by decide)) f
    · exact back (.inr (.inr (.inr (.inl ⟨.refl _⟩)))) (cartan_E (by decide)) f
    · exact back (.inr (.inr (.inr (.inr ⟨.refl _⟩)))) (cartan_E (by decide)) f

end Dynkin

#print axioms Dynkin.titsPositive_iff_dynkin
#print axioms Dynkin.titsPositive_iff_tripod
#print axioms Dynkin.titsPositive_iff_cartan
end ToposProof.Representations
