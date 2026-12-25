import representation.DynkinShapes

/-! Positivity of the Tits form forces three arms.

Let E be the number of edges and V the number of vertices of a connected graph
with positive form. The vector 1 has the value V - E, so E < V. Send each
vertex other than a chosen root c to an edge towards a vertex closer to c. This
map is injective, so it is a bijection and the graph is a tree rooted at c.

Let L be the number of vertices with exactly one edge end. The vector with value
1 at these vertices and 2 elsewhere has form at most 4 - L, hence L ≤ 3. Since
the numbers deg v - 2 add up to -2, either no degree exceeds two, or there is
one vertex of degree three and all other degrees are at most two. Take that
vertex as the root, or a vertex of degree at most one in the first case. Every
other vertex then has at most one child, so a vertex is determined by its
distance from the root and its ancestor next to the root. -/
namespace ToposProof.Representations.Dynkin
open Finset
variable {V E : Type}

/-- Vertices reached from `c` along `n` edges. -/
inductive Reach (u : E → Bool → V) (c : V) : ℕ → V → Prop
  | zero : Reach u c 0 c
  | succ {n : ℕ} (e : E) (b : Bool) : Reach u c n (u e b) → Reach u c (n + 1) (u e (!b))

theorem Reach.last {u : E → Bool → V} {c v : V} {n : ℕ} (h : Reach u c n v) (hv : v ≠ c) :
    ∃ e b m, u e b = v ∧ Reach u c m (u e (!b)) ∧ m + 1 = n := by
  cases h with
  | zero => exact absurd rfl hv
  | succ e b h => exact ⟨e, !b, _, rfl, by simpa using h, rfl⟩

/-- A tree with root `c`: every other vertex has one edge towards the root, and
these are all the edges. -/
structure Rooted (u : E → Bool → V) (c : V) where
  height : V → ℕ
  parent : V → V
  edge : {v // v ≠ c} ≃ E
  root : height c = 0
  step : ∀ v, v ≠ c → height (parent v) + 1 = height v
  ends : ∀ v, s(u (edge v) true, u (edge v) false) = s(v.1, parent v)

variable [Fintype V] [Fintype E] {u : E → Bool → V}

theorem card_ne [DecidableEq V] (c : V) :
    Fintype.card V = Fintype.card {v // v ≠ c} + 1 := by
  rw [← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe c).symm

/-- A connected graph with fewer edges than vertices is a rooted tree. -/
theorem exists_rooted
    (conn : ∀ i j, Relation.EqvGen (fun i j => ∃ x, u x true = i ∧ u x false = j) i j)
    (card : Fintype.card E < Fintype.card V) (c : V) : Nonempty (Rooted u c) := by
  classical
  have same (i j : V) : (∃ n, Reach u c n i) ↔ ∃ n, Reach u c n j := by
    induction conn i j with
    | rel i j h =>
      obtain ⟨x, rfl, rfl⟩ := h
      exact ⟨fun ⟨n, h⟩ => ⟨n + 1, .succ x true h⟩, fun ⟨n, h⟩ => ⟨n + 1, .succ x false h⟩⟩
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  have ex (v : V) : ∃ n, Reach u c n v := (same c v).1 ⟨0, .zero⟩
  let h (v : V) : ℕ := Nat.find (ex v)
  have low (v : V) (hv : v ≠ c) : ∃ e b, u e b = v ∧ h (u e (!b)) + 1 = h v := by
    obtain ⟨e, b, m, hb, r, hm⟩ := (Nat.find_spec (ex v)).last hv
    refine ⟨e, b, hb, le_antisymm ?_ ?_⟩
    · have : h (u e (!b)) ≤ m := Nat.find_min' _ r
      change _ ≤ Nat.find (ex v)
      omega
    · refine Nat.find_min' _ ?_
      have := Reach.succ e (!b) (Nat.find_spec (ex (u e (!b))))
      rwa [Bool.not_not, hb] at this
  choose e b hb hh using low
  let g (v : {v // v ≠ c}) : E := e v.1 v.2
  have inj : Function.Injective g := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ q
    change e v hv = e w hw at q
    apply Subtype.ext
    have a := hb v hv
    have a' := hh v hv
    rw [q] at a a'
    by_cases k : b v hv = b w hw
    · exact a.symm.trans (k ▸ hb w hw)
    · have k : b v hv = !b w hw := by
        cases hb : b v hv <;> cases hb' : b w hw <;> simp_all
      have d := hh w hw
      rw [k, Bool.not_not, hb w hw] at a'
      rw [k] at a
      rw [a] at d
      omega
  have bij : Function.Bijective g := inj.bijective_of_nat_card_le (by
    have := card_ne c
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega)
  refine ⟨⟨h, fun v => if hv : v = c then c else u (e v hv) (!b v hv), .ofBijective g bij,
    Nat.le_zero.1 (Nat.find_min' _ .zero), fun v hv => ?_, fun ⟨v, hv⟩ => ?_⟩⟩
  · simpa [hv] using hh v hv
  · change s(u (e v hv) true, u (e v hv) false) = s(v, dite _ _ _)
    rw [dite_eq_right hv]
    have := hb v hv
    cases k : b v hv <;> rw [k] at this
    · rw [this, Sym2.eq_swap]; rfl
    · rw [this]; rfl

section Degree
variable [DecidableEq V]

/-- The number of edge ends at a vertex. -/
def deg (u : E → Bool → V) (v : V) : ℕ :=
  ∑ e, ((if u e true = v then 1 else 0) + if u e false = v then 1 else 0)

theorem sum_deg (f : V → ℤ) :
    ∑ v, f v * deg u v = ∑ e, (f (u e true) + f (u e false)) := by
  simp only [deg, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp [mul_add, sum_add_distrib]

theorem deg_rooted {c : V} (r : Rooted u c) (v : V) : deg u v =
    (if v = c then 0 else 1) + #{w | w ≠ c ∧ r.parent w = v} := by
  have h (w : {w // w ≠ c}) :
      ((if u (r.edge w) true = v then 1 else 0) + if u (r.edge w) false = v then 1 else 0) =
      (if w.1 = v then 1 else 0) + if r.parent w = v then 1 else 0 := by
    have := r.ends w
    rw [Sym2.eq_iff] at this
    rcases this with ⟨h, k⟩ | ⟨h, k⟩
    · rw [h, k]
    · rw [h, k, add_comm]
  rw [deg, ← r.edge.sum_comp, sum_congr rfl fun w _ => h w, sum_add_distrib]
  have s (f : V → ℕ) : ∑ w : {w // w ≠ c}, f w = ∑ w, if w ≠ c then f w else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) f).symm
  rw [s fun w => if w = v then 1 else 0, s fun w => if r.parent w = v then 1 else 0, card_filter]
  congr 1
  · rw [sum_eq_single v (fun w _ h => by simp [h]) (by simp)]
    simp
  · exact sum_congr rfl fun w _ => by rw [ite_and]

/-- The degrees in a connected graph with positive form. -/
theorem exists_root [Nonempty V]
    (conn : ∀ i j, Relation.EqvGen (fun i j => ∃ x, u x true = i ∧ u x false = j) i j)
    (pos : ∀ d : V → ℕ, d ≠ 0 →
      0 < ∑ v, (d v : ℤ) * d v - ∑ e, (d (u e true) : ℤ) * d (u e false)) :
    Fintype.card E < Fintype.card V ∧
      ∃ c, (deg u c = 3 ∨ deg u c ≤ 1) ∧ ∀ v, v ≠ c → deg u v ≤ 2 := by
  obtain ⟨o⟩ := ‹Nonempty V›
  have card : Fintype.card E < Fintype.card V := by
    have := pos (fun _ => 1) fun z => one_ne_zero (congrFun z o)
    simp at this
    omega
  refine ⟨card, ?_⟩
  have eq : Fintype.card V = Fintype.card E + 1 := by
    obtain ⟨r⟩ := exists_rooted conn card o
    rw [card_ne o, Fintype.card_congr r.edge]
  have total : ∑ v, (deg u v : ℤ) = 2 * Fintype.card E := by
    have := sum_deg (u := u) fun _ => 1
    simp only [one_mul] at this
    rw [this]
    simp [mul_comm]
  let l (v : V) : ℤ := if deg u v = 1 then 1 else 0
  have leaves : ∑ v, l v ≤ 3 := by
    have p := pos (fun v => if deg u v = 1 then 1 else 2) fun z => by
      have := congrFun z o
      simp only [Pi.zero_apply] at this
      split_ifs at this
    have a : ∑ v, ((if deg u v = 1 then 1 else 2 : ℕ) : ℤ) * (if deg u v = 1 then 1 else 2 : ℕ) =
        ∑ v, (4 - 3 * l v) := sum_congr rfl fun v _ => by
      simp only [l]; split_ifs <;> norm_num
    have b : ∑ e, (4 - 2 * (l (u e true) + l (u e false))) ≤
        ∑ e, ((if deg u (u e true) = 1 then 1 else 2 : ℕ) : ℤ) *
          (if deg u (u e false) = 1 then 1 else 2 : ℕ) := sum_le_sum fun e _ => by
      simp only [l]; split_ifs <;> norm_num
    have k : ∑ v, l v * deg u v = ∑ v, l v := sum_congr rfl fun v _ => by
      simp only [l]; split_ifs with h
      · rw [h]; rfl
      · simp
    rw [sum_deg] at k
    rw [a] at p
    simp only [sum_sub_distrib, ← mul_sum, k, sum_const, card_univ, nsmul_eq_mul] at p b
    have : (Fintype.card V : ℤ) = Fintype.card E + 1 := by exact_mod_cast eq
    linarith
  by_cases big : ∃ c, 3 ≤ deg u c
  · obtain ⟨c, hc⟩ := big
    obtain ⟨r⟩ := exists_rooted conn card c
    let g (v : V) : ℤ := deg u v - 2 + l v
    have nonneg (v : V) : 0 ≤ g v := by
      have h := deg_rooted r v
      simp only [g, l]
      by_cases q : v = c
      · rw [q]; split_ifs <;> omega
      · rw [ite_eq_right q] at h; split_ifs <;> omega
    have sum : ∑ v, g v ≤ 1 := by
      simp only [g, sum_add_distrib, sum_sub_distrib, total, sum_const, card_univ, nsmul_eq_mul]
      have : (Fintype.card V : ℤ) = Fintype.card E + 1 := by exact_mod_cast eq
      linarith
    have gc : g c = deg u c - 2 := by simp [g, l, show deg u c ≠ 1 by omega]
    refine ⟨c, .inl ?_, fun v hv => ?_⟩
    · have := (single_le_sum (fun v _ => nonneg v) (mem_univ c)).trans sum
      omega
    · by_contra h
      have gv : g v = deg u v - 2 := by simp [g, l, show deg u v ≠ 1 by omega]
      have := (add_le_sum (fun v _ => nonneg v) (mem_univ v) (mem_univ c) hv).trans sum
      omega
  · push Not at big
    obtain ⟨c, hc⟩ : ∃ c, deg u c ≤ 1 := by
      by_contra h
      push Not at h
      have : ∑ _v : V, (2 : ℤ) ≤ ∑ v, (deg u v : ℤ) := sum_le_sum fun v _ => by
        have := h v
        omega
      rw [total, sum_const, card_univ, nsmul_eq_mul] at this
      omega
    exact ⟨c, .inr hc, fun v _ => Nat.le_of_lt_succ (big v)⟩

omit [Fintype E] in
/-- A rooted tree is a union of three arms if only the root may have more than
one child and the children of the root have different labels. -/
theorem Rooted.arms {c : V} (r : Rooted u c) (f : V → Fin 3)
    (one : ∀ v w, v ≠ c → w ≠ c → r.parent v = r.parent w → r.parent v ≠ c ∨ f v = f w → v = w) :
    ∃ (a : Fin 3 → ℕ) (φ : Arms a ≃ V) (ψ : (Σ i, Fin (a i)) ≃ E),
      (∀ v, s(φ (some v), φ (Arms.parent v)) = s(u (ψ v) true, u (ψ v) false)) ∧
      ∀ i, 0 < a i ↔ ∃ w, w ≠ c ∧ r.parent w = c ∧ f w = i := by
  have zero {v : V} (h : r.height v = 0) : v = c := by
    by_contra hv
    have := r.step v hv
    omega
  have ne {v : V} (h : r.height v ≠ 0) : v ≠ c := fun q => h (q ▸ r.root)
  let g (v : V) : Fin 3 := f (r.parent^[r.height v - 1] v)
  have low {v : V} (h : r.height v = 1) : g v = f v := by simp [g, h]
  have up {v : V} (h : r.parent v ≠ c) (hv : v ≠ c) : g (r.parent v) = g v := by
    have s := r.step v hv
    have : r.height (r.parent v) ≠ 0 := fun q => h (zero q)
    simp only [g]
    rw [show r.height v - 1 = (r.height (r.parent v) - 1) + 1 by omega, Function.iterate_succ_apply]
  have inj (n : ℕ) : ∀ v w, r.height v = n + 1 → r.height w = n + 1 → g v = g w → v = w := by
    induction n with
    | zero =>
      intro v w hv hw q
      have nv := ne (by omega : r.height v ≠ 0)
      have nw := ne (by omega : r.height w ≠ 0)
      have pv := zero (by have := r.step v nv; omega : r.height (r.parent v) = 0)
      have pw := zero (by have := r.step w nw; omega : r.height (r.parent w) = 0)
      exact one v w nv nw (pv.trans pw.symm) (.inr (by rwa [low hv, low hw] at q))
    | succ n ih =>
      intro v w hv hw q
      have nv := ne (by omega : r.height v ≠ 0)
      have nw := ne (by omega : r.height w ≠ 0)
      have sv := r.step v nv
      have sw := r.step w nw
      have pv := ne (by omega : r.height (r.parent v) ≠ 0)
      have pw := ne (by omega : r.height (r.parent w) ≠ 0)
      exact one v w nv nw (ih _ _ (by omega) (by omega) (by rw [up pv nv, up pw nw, q])) (.inl pv)
  have down (n k : ℕ) : ∀ v, r.height v = n + k + 1 → ∃ w, r.height w = k + 1 ∧ g w = g v := by
    induction n with
    | zero => exact fun v h => ⟨v, by omega, rfl⟩
    | succ n ih =>
      intro v h
      have nv := ne (by omega : r.height v ≠ 0)
      have sv := r.step v nv
      have pv := ne (by omega : r.height (r.parent v) ≠ 0)
      obtain ⟨w, hw, q⟩ := ih (r.parent v) (by omega)
      exact ⟨w, hw, q.trans (up pv nv)⟩
  let a (i : Fin 3) : ℕ := ({v | g v = i} : Finset V).sup r.height
  have le (v : V) : r.height v ≤ a (g v) := le_sup (f := r.height) (by simp)
  have surj (i : Fin 3) (k : ℕ) (hk : k < a i) : ∃ v, r.height v = k + 1 ∧ g v = i := by
    obtain ⟨v, hv, h⟩ := Finset.lt_sup_iff.1 hk
    obtain ⟨w, hw, q⟩ := down (r.height v - k - 1) k v (by omega)
    exact ⟨w, hw, q.trans (by simpa using hv)⟩
  have pos {v : V} (hv : v ≠ c) : 0 < r.height v := by
    have := r.step v hv
    omega
  let p (v : {v // v ≠ c}) : Σ i, Fin (a i) :=
    ⟨g v, r.height v - 1, by have := pos v.2; have := le v; omega⟩
  have bij : Function.Bijective p := by
    constructor
    · intro v w q
      have q1 : g v = g w := congrArg Sigma.fst q
      have q2 : r.height v - 1 = r.height w - 1 := congrArg (fun x => x.2.val) q
      have := pos v.2
      have := pos w.2
      exact Subtype.ext (inj (r.height v - 1) v w (by omega) (by omega) q1)
    · rintro ⟨i, k, hk⟩
      obtain ⟨v, hv, rfl⟩ := surj i k hk
      refine ⟨⟨v, ne (by omega)⟩, ?_⟩
      simp only [p]
      congr 2
      omega
  let q := Equiv.ofBijective p bij
  let φ : Arms a ≃ V := q.symm.optionCongr.trans (Equiv.optionSubtypeNe c)
  have some_eq (v : {v // v ≠ c}) : φ (some (p v)) = v := by
    change Equiv.optionSubtypeNe c (some (q.symm (q v))) = v
    rw [q.symm_apply_apply]
    simp
  refine ⟨a, φ, q.symm.trans r.edge, fun v => ?_, fun i => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨v, rfl⟩ := q.surjective v
    rw [Equiv.trans_apply, q.symm_apply_apply, r.ends]
    change s(φ (some (p v)), φ (Arms.parent (p v))) = _
    rw [some_eq]
    congr 2
    have sv := r.step v v.2
    by_cases h : r.parent v = c
    · rw [h, r.root] at sv
      rw [Arms.parent_none (show r.height v - 1 = 0 by omega), h]
      rfl
    · have := pos h
      rw [Arms.parent_some (w := p ⟨r.parent v, h⟩) (up h v.2)
        (show r.height (r.parent v) - 1 + 1 = r.height v - 1 by omega), some_eq]
  · obtain ⟨w, hw, rfl⟩ := surj i 0 h
    have nw := ne (by omega : r.height w ≠ 0)
    exact ⟨w, nw, zero (by have := r.step w nw; omega), (low hw).symm⟩
  · rintro ⟨w, nw, pw, rfl⟩
    have h := r.step w nw
    rw [pw, r.root] at h
    have := le w
    rw [low h.symm] at this
    omega

end Degree

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- A connected quiver with positive Tits form has one arm or three. -/
theorem exists_arms [Nonempty Q]
    (conn : ∀ i j : Q, Relation.EqvGen (fun i j => Nonempty (i ⟶ j)) i j) (pos : TitsPositive Q) :
    ∃ a, Nonempty (GraphIso (Arms a) Q) ∧ ((a 1 = 0 ∧ a 2 = 0) ∨ ∀ i, 0 < a i) := by
  classical
  have : Fintype (Arrows Q) := Fintype.ofFinite _
  have conn (i j : Q) : Relation.EqvGen
      (fun i j => ∃ x, tip x true = i ∧ tip x false = j) i j :=
    (conn i j).mono fun i j ⟨a⟩ => ⟨⟨i, j, a⟩, rfl, rfl⟩
  obtain ⟨card, c, hc, two⟩ := exists_root conn fun d n => by
    have := pos d n
    rwa [tits_arrows] at this
  obtain ⟨r⟩ := exists_rooted conn card c
  have single (v w : Q) (hv : v ≠ c) (hw : w ≠ c) (q : r.parent v = r.parent w)
      (h : deg tip (r.parent v) ≤ if r.parent v = c then 1 else 2) : v = w := by
    rw [deg_rooted r] at h
    have h : #{w | w ≠ c ∧ r.parent w = r.parent v} ≤ 1 := by split_ifs at h <;> omega
    exact card_le_one.1 h v (by simp [hv]) w (by simp [hw, q])
  rcases hc with hc | hc
  · let s : Finset Q := {w | w ≠ c ∧ r.parent w = c}
    have hs : Fintype.card s = 3 := by
      rw [Fintype.card_coe]
      simpa [deg_rooted r] using hc
    let e := Fintype.equivFinOfCardEq hs
    let f (v : Q) : Fin 3 := if h : v ∈ s then e ⟨v, h⟩ else 0
    obtain ⟨a, φ, ψ, ends, h⟩ := r.arms f fun v w hv hw q h => by
      by_cases k : r.parent v = c
      · have mv : v ∈ s := by simp [s, hv, k]
        have mw : w ∈ s := by simp [s, hw, ← q, k]
        have h := h.resolve_left (not_not.2 k)
        simp only [f, dite_eq_left mv, dite_eq_left mw] at h
        exact congrArg Subtype.val (e.injective h)
      · exact single v w hv hw q (by rw [ite_eq_right k]; exact two _ k)
    refine ⟨a, ⟨⟨φ, (Arms.arrows a).symm.trans ψ, ?_⟩⟩, .inr fun i => (h i).2 ?_⟩
    · rintro ⟨_, _, v, rfl, rfl⟩
      exact ends v
    · have m := (e.symm i).2
      refine ⟨e.symm i, ?_, ?_, ?_⟩
      · exact (mem_filter.1 m).2.1
      · exact (mem_filter.1 m).2.2
      · simp only [f, dite_eq_left m]
        exact e.apply_symm_apply i
  · obtain ⟨a, φ, ψ, ends, h⟩ := r.arms (fun _ => 0) fun v w hv hw q _ => by
      refine single v w hv hw q ?_
      split_ifs with k
      · rwa [k]
      · exact two _ k
    refine ⟨a, ⟨⟨φ, (Arms.arrows a).symm.trans ψ, ?_⟩⟩, .inl ?_⟩
    · rintro ⟨_, _, v, rfl, rfl⟩
      exact ends v
    · have z (i : Fin 3) (hi : i ≠ 0) : a i = 0 := by
        by_contra n
        obtain ⟨_, _, _, q⟩ := (h i).1 (Nat.pos_of_ne_zero n)
        exact hi q.symm
      exact ⟨z 1 (by decide), z 2 (by decide)⟩

end ToposProof.Representations.Dynkin
