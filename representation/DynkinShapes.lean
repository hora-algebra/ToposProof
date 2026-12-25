import representation.MinimalEnd
import representation.ValenceTwo
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Option

/-! Three arms joined at a centre, and the Tits form on them.

An isomorphism of underlying graphs is a bijection on vertices and a bijection
on edges that respects the unordered pair of ends. The Tits form only depends on
the underlying graph.

`Arms a` has a centre and three arms with a 0, a 1 and a 2 further vertices, and
every edge points towards the centre. Completing squares from the end of an arm
gives 2(a+1) S + a x² ≥ 0, where S is the contribution of an arm of length a
to the form and x the value at the centre. With p = a 0 + 1, q = a 1 + 1 and
r = a 2 + 1 the form is therefore positive if 1/p + 1/q + 1/r > 1. -/
namespace ToposProof.Representations
open Finset

/-- An isomorphism of the underlying graphs, multiple edges and loops included.
The orientation of the edges is forgotten. -/
structure GraphIso (P Q : Type) [Quiver.{0} P] [Quiver.{0} Q] where
  vertex : P ≃ Q
  edge : Arrows P ≃ Arrows Q
  ends : ∀ x, s(vertex x.1, vertex x.2.1) = s((edge x).1, (edge x).2.1)

namespace GraphIso
variable {P Q R : Type} [Quiver.{0} P] [Quiver.{0} Q] [Quiver.{0} R]

def refl (P : Type) [Quiver.{0} P] : GraphIso P P := ⟨.refl _, .refl _, fun _ => rfl⟩

def symm (f : GraphIso P Q) : GraphIso Q P where
  vertex := f.vertex.symm
  edge := f.edge.symm
  ends x := by
    obtain ⟨y, rfl⟩ := f.edge.surjective x
    have h := congrArg (Sym2.map f.vertex.symm) (f.ends y)
    simp only [Sym2.map_mk, Equiv.symm_apply_apply] at h
    rw [Equiv.symm_apply_apply]
    exact h.symm

def trans (f : GraphIso P Q) (g : GraphIso Q R) : GraphIso P R where
  vertex := f.vertex.trans g.vertex
  edge := f.edge.trans g.edge
  ends x := by
    have h := congrArg (Sym2.map g.vertex) (f.ends x)
    simp only [Sym2.map_mk] at h
    exact h.trans (g.ends _)

/-- An isomorphism of quivers is one of the underlying graphs. -/
def ofQuiver (f : QuiverIso P Q) : GraphIso P Q where
  vertex := f.vertex
  edge := Equiv.sigmaCongr f.vertex fun i => Equiv.sigmaCongr f.vertex fun j => f.edge i j
  ends _ := rfl

end GraphIso

section Form
variable {P Q : Type} [Quiver.{0} P] [Quiver.{0} Q] [Fintype P] [Fintype Q]

/-- The Tits form, with the products summed over the edges. -/
theorem tits_arrows [inst : Fintype (Arrows Q)] (x : Q → ℤ) :
    Tits.tits (edges Q) x = ∑ i, x i * x i - ∑ e : Arrows Q, x e.1 * x e.2.1 := by
  classical
  have (i j : Q) : Finite (i ⟶ j) := Finite.of_injective
    (fun a => (⟨i, j, a⟩ : Arrows Q)) fun _ _ h => edge_eq h
  have (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite _
  have h : ∑ e : Arrows Q, x e.1 * x e.2.1 = ∑ i, ∑ j, ∑ _a : i ⟶ j, x i * x j := by
    rw [show inst = Sigma.instFintype from Subsingleton.elim _ _, Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => Fintype.sum_sigma _
  rw [h, Tits.tits, Tits.euler, sum_comm (f := fun i j => (edges Q i j : ℤ) * (x i * x j))]
  refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [sum_const, card_univ, edges, Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm (x j)]

/-- The Tits form depends on the underlying graph only. -/
theorem GraphIso.tits [∀ i j : Q, Finite (i ⟶ j)] (f : GraphIso P Q) (x : Q → ℤ) :
    Tits.tits (edges P) (x ∘ f.vertex) = Tits.tits (edges Q) x := by
  have : Fintype (Arrows Q) := Fintype.ofFinite _
  have : Fintype (Arrows P) := Fintype.ofEquiv _ f.edge.symm
  rw [tits_arrows, tits_arrows]
  congr 1
  · exact f.vertex.sum_comp fun i => x i * x i
  · rw [← f.edge.sum_comp]
    refine sum_congr rfl fun e _ => ?_
    have h := f.ends e
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, k⟩ | ⟨h, k⟩
    · rw [Function.comp, Function.comp, h, k]
    · rw [Function.comp, Function.comp, h, k, mul_comm]

/-- Positivity on nonzero vectors of natural numbers. -/
def TitsPositive (Q : Type) [Quiver.{0} Q] [Fintype Q] : Prop :=
  ∀ d : Q → ℕ, d ≠ 0 → 0 < Tits.tits (edges Q) (Tits.cast d)

theorem TitsPositive.transport [∀ i j : Q, Finite (i ⟶ j)] (f : GraphIso P Q)
    (h : TitsPositive P) : TitsPositive Q := fun d n => by
  rw [← f.tits]
  exact h (d ∘ f.vertex) fun z => n (funext fun i => by
    simpa using congrFun z (f.vertex.symm i))

end Form

/-- A centre and three arms with `a 0`, `a 1` and `a 2` further vertices. The
vertex `some ⟨i, k⟩` has distance `k + 1` from the centre. -/
def Arms (a : Fin 3 → ℕ) : Type := Option (Σ i, Fin (a i))

namespace Arms
variable {a : Fin 3 → ℕ}

/-- The next vertex on the way to the centre. -/
def parent : (Σ i, Fin (a i)) → Arms a
  | ⟨_, 0, _⟩ => none
  | ⟨i, k + 1, h⟩ => some ⟨i, k, Nat.lt_of_succ_lt h⟩

theorem parent_none {v : Σ i, Fin (a i)} (h : v.2.val = 0) : parent v = none := by
  obtain ⟨i, _ | k, hk⟩ := v
  · rfl
  · cases h

theorem parent_some {v w : Σ i, Fin (a i)} (h : w.1 = v.1) (k : w.2.val + 1 = v.2.val) :
    parent v = some w := by
  obtain ⟨i, _ | l, hl⟩ := v
  · cases k
  · obtain ⟨j, m, hm⟩ := w
    obtain rfl : j = i := h
    obtain rfl : m = l := Nat.succ.inj k
    rfl

/-- One edge from each vertex outside the centre to the next one. -/
instance quiver : Quiver.{0} (Arms a) := ⟨fun x y => {v // x = some v ∧ y = parent v}⟩

instance : Fintype (Arms a) := inferInstanceAs (Fintype (Option (Σ i, Fin (a i))))
instance : DecidableEq (Arms a) := inferInstanceAs (DecidableEq (Option (Σ i, Fin (a i))))
instance (x y : Arms a) : Finite (x ⟶ y) :=
  inferInstanceAs (Finite {v : Σ i, Fin (a i) // x = some v ∧ y = parent v})

def arrows (a : Fin 3 → ℕ) : (Σ i, Fin (a i)) ≃ Arrows (Arms a) where
  toFun v := ⟨some v, parent v, v, rfl, rfl⟩
  invFun e := e.2.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_, _, v, rfl, rfl⟩
    rfl

/-- The order of the arms does not matter. -/
def permute (σ : Equiv.Perm (Fin 3)) : GraphIso (Arms (a ∘ σ)) (Arms a) where
  vertex := (Equiv.sigmaCongrLeft (β := fun i => Fin (a i)) σ).optionCongr
  edge := (arrows _).symm.trans
    ((Equiv.sigmaCongrLeft (β := fun i => Fin (a i)) σ).trans (arrows a))
  ends := by
    rintro ⟨_, _, ⟨i, _ | k, hk⟩, rfl, rfl⟩ <;> rfl

/-! ### The form along the arms -/

/-- The value before position k, starting with x. -/
def before (x : ℤ) (d : ℕ → ℤ) : ℕ → ℤ
  | 0 => x
  | k + 1 => d k

/-- The contribution of an arm of length n whose centre has the value x. -/
def arm (n : ℕ) (x : ℤ) (d : ℕ → ℤ) : ℤ := ∑ k ∈ range n, (d k * d k - d k * before x d k)

theorem arm_succ (n : ℕ) (x : ℤ) (d : ℕ → ℤ) :
    arm (n + 1) x d = d 0 * d 0 - d 0 * x + arm n (d 0) fun k => d (k + 1) := by
  rw [arm, sum_range_succ', add_comm]
  refine congrArg _ (sum_congr rfl fun k _ => ?_)
  cases k <;> rfl

theorem arm_bound (n : ℕ) : ∀ x d, 0 ≤ 2 * (n + 1) * arm n x d + n * x ^ 2 := by
  induction n with
  | zero => intro x d; simp [arm]
  | succ n ih =>
    intro x d
    have h := ih (d 0) fun k => d (k + 1)
    rw [arm_succ]
    set s := arm n (d 0) fun k => d (k + 1)
    push_cast
    have key : 0 ≤ ((n : ℤ) + 1) *
        (2 * (n + 1 + 1) * (d 0 * d 0 - d 0 * x + s) + (n + 1) * x ^ 2) := by
      have : 0 ≤ ((n : ℤ) + 2) * (2 * (n + 1) * s + n * d 0 ^ 2) :=
        mul_nonneg (by positivity) h
      linarith [sq_nonneg (((n : ℤ) + 2) * d 0 - (n + 1) * x)]
    exact nonneg_of_mul_nonneg_right key (by positivity)

theorem arm_nonneg (n : ℕ) (d : ℕ → ℤ) : 0 ≤ arm n 0 d := by
  have h := arm_bound n 0 d
  rw [zero_pow two_ne_zero, mul_zero, add_zero] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

theorem arm_zero (n : ℕ) : ∀ d, arm n 0 d ≤ 0 → ∀ k < n, d k = 0 := by
  induction n with
  | zero => intro d _ k hk; omega
  | succ n ih =>
    intro d h k hk
    rw [arm_succ] at h
    have b := arm_bound n (d 0) fun k => d (k + 1)
    have z : d 0 = 0 := by
      by_contra ne
      have p : 0 < d 0 ^ 2 := by positivity
      have m := mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ 2 * (n + 1) by positivity)
      have q : 0 < ((n : ℤ) + 2) * d 0 ^ 2 := by positivity
      linarith
    cases k with
    | zero => exact z
    | succ k =>
      rw [z] at h
      exact ih _ (by simpa using h) k (by omega)

/-- The values along an arm, extended by zero. -/
def along (x : Arms a → ℤ) (i : Fin 3) (k : ℕ) : ℤ :=
  if h : k < a i then x (some ⟨i, k, h⟩) else 0

theorem tits_arms (x : Arms a → ℤ) :
    Tits.tits (edges (Arms a)) x = x none ^ 2 + ∑ i, arm (a i) (x none) (along x i) := by
  have : Fintype (Arrows (Arms a)) := Fintype.ofEquiv _ (arrows a)
  rw [tits_arrows, ← (arrows a).sum_comp]
  have h : ∑ i, x i * x i = x none * x none + ∑ v : Σ i, Fin (a i), x (some v) * x (some v) :=
    Fintype.sum_option fun i : Option (Σ i, Fin (a i)) => x i * x i
  rw [h, add_sub_assoc, ← sum_sub_distrib, Fintype.sum_sigma, sq]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [arm, ← Fin.sum_univ_eq_sum_range
    fun k => along x i k * along x i k - along x i k * before (x none) (along x i) k]
  refine sum_congr rfl fun ⟨k, hk⟩ _ => ?_
  change _ - x (some ⟨i, k, hk⟩) * x (parent ⟨i, k, hk⟩) = _
  cases k with
  | zero => simp [along, before, hk, parent]
  | succ k => simp [along, before, hk, Nat.lt_of_succ_lt hk, parent]

/-- The inequality 1/p + 1/q + 1/r > 1, without denominators. -/
def Large (p q r : ℕ) : Prop := p * q * r < q * r + p * r + p * q

theorem positive (h : Large (a 0 + 1) (a 1 + 1) (a 2 + 1)) : TitsPositive (Arms a) := by
  intro d n
  rw [tits_arms, Fin.sum_univ_three]
  set x := Tits.cast d with hx
  by_cases z : x none = 0
  · rw [z]
    have e (i) := arm_nonneg (a i) (along x i)
    by_contra c
    have nil (i) : arm (a i) 0 (along x i) ≤ 0 := by
      have := e 0
      have := e 1
      have := e 2
      fin_cases i
      · change arm (a 0) 0 (along x 0) ≤ 0; linarith
      · change arm (a 1) 0 (along x 1) ≤ 0; linarith
      · change arm (a 2) 0 (along x 2) ≤ 0; linarith
    refine n (funext fun v => Int.natCast_eq_zero.mp ?_)
    change x v = 0
    rcases v with _ | ⟨i, k, hk⟩
    · exact z
    · simpa [along, hk] using arm_zero _ _ (nil i) k hk
  · have b (i) := arm_bound (a i) (x none) (along x i)
    have b0 := b 0
    have b1 := b 1
    have b2 := b 2
    unfold Large at h
    have h : ((a 0 : ℤ) + 1) * (a 1 + 1) * (a 2 + 1) <
      (a 1 + 1) * (a 2 + 1) + (a 0 + 1) * (a 2 + 1) + (a 0 + 1) * (a 1 + 1) := by exact_mod_cast h
    have s : 0 < x none ^ 2 := by positivity
    generalize arm (a 0) (x none) (along x 0) = s0 at *
    generalize arm (a 1) (x none) (along x 1) = s1 at *
    generalize arm (a 2) (x none) (along x 2) = s2 at *
    generalize x none ^ 2 = y at *
    have c0 := mul_nonneg (show 0 ≤ ((a 1 : ℤ) + 1) * (a 2 + 1) by positivity) b0
    have c1 := mul_nonneg (show 0 ≤ ((a 0 : ℤ) + 1) * (a 2 + 1) by positivity) b1
    have c2 := mul_nonneg (show 0 ≤ ((a 0 : ℤ) + 1) * (a 1 + 1) by positivity) b2
    have c := mul_pos (sub_pos.mpr h) s
    refine pos_of_mul_pos_right (a := 2 * (((a 0 : ℤ) + 1) * (a 1 + 1) * (a 2 + 1))) ?_
      (by positivity)
    linarith

/-! ### Null vectors -/

theorem arm_tail {m : ℕ} {d : ℕ → ℤ} (h : ∀ k, m ≤ k → d k = 0) (x : ℤ) {n : ℕ} (hn : m ≤ n) :
    arm n x d = arm m x d := by
  refine (sum_subset (range_subset_range.mpr hn) fun k _ hk => ?_).symm
  rw [h k (by simpa using hk)]
  simp

/-- The value m at the centre, decreasing by s i in each step along the i-th arm. -/
def ramp (m : ℕ) (s : Fin 3 → ℕ) : Arms a → ℕ
  | none => m
  | some ⟨i, k, _⟩ => m - s i * (k + 1)

theorem ramp_arm (m : ℕ) (s : Fin 3 → ℕ) (i : Fin 3) (l : ℕ) (hl : l ≤ a i)
    (h : m ≤ s i * (l + 1)) : arm (a i) (Tits.cast (ramp (a := a) m s) none)
      (along (Tits.cast (ramp (a := a) m s)) i) = arm l m fun k => ((m - s i * (k + 1) : ℕ) : ℤ) := by
  have zero (k) (hk : l ≤ k) : m - s i * (k + 1) = 0 :=
    Nat.sub_eq_zero_of_le (h.trans (Nat.mul_le_mul_left _ (by omega)))
  have e : along (Tits.cast (ramp (a := a) m s)) i =
      fun k => ((m - s i * (k + 1) : ℕ) : ℤ) := by
    funext k
    by_cases hk : k < a i
    · simp [along, hk, Tits.cast, ramp]
    · simp [along, hk, zero k (by omega)]
  rw [e]
  exact arm_tail (fun k hk => by rw [zero k hk]; rfl) _ hl

theorem ramp_bad (m : ℕ) (hm : m ≠ 0) (s l : Fin 3 → ℕ) (hl : ∀ i, l i ≤ a i)
    (h : ∀ i, m ≤ s i * (l i + 1))
    (e : (m : ℤ) ^ 2 + ∑ i, arm (l i) m (fun k => ((m - s i * (k + 1) : ℕ) : ℤ)) ≤ 0) :
    ¬ TitsPositive (Arms a) := fun p => by
  have q := p (ramp m s) fun z => hm (congrFun z none)
  rw [tits_arms, sum_congr rfl fun i _ => ramp_arm m s i (l i) (hl i) (h i)] at q
  exact absurd e (not_le.mpr q)

/-- The arms 2, 2, 2 carry the null vector of the extended diagram of E₆. -/
theorem not_positive_six (h0 : 2 ≤ a 0) (h1 : 2 ≤ a 1) (h2 : 2 ≤ a 2) :
    ¬ TitsPositive (Arms a) :=
  ramp_bad 3 (by decide) ![1, 1, 1] ![2, 2, 2] (by simp [Fin.forall_fin_succ, *])
    (by decide) (by decide)

/-- The arms 1, 3, 3 carry the null vector of the extended diagram of E₇. -/
theorem not_positive_seven (h0 : 1 ≤ a 0) (h1 : 3 ≤ a 1) (h2 : 3 ≤ a 2) :
    ¬ TitsPositive (Arms a) :=
  ramp_bad 4 (by decide) ![2, 1, 1] ![1, 3, 3] (by simp [Fin.forall_fin_succ, *])
    (by decide) (by decide)

/-- The arms 1, 2, 5 carry the null vector of the extended diagram of E₈. -/
theorem not_positive_eight (h0 : 1 ≤ a 0) (h1 : 2 ≤ a 1) (h2 : 5 ≤ a 2) :
    ¬ TitsPositive (Arms a) :=
  ramp_bad 6 (by decide) ![3, 2, 1] ![1, 2, 5] (by simp [Fin.forall_fin_succ, *])
    (by decide) (by decide)

end Arms
end ToposProof.Representations
