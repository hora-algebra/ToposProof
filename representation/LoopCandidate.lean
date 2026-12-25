import representation.ParallelCandidate

/-! The internal finiteness condition fails when arbitrarily long paths end
at one vertex.

Over the slice at a vertex `i` take the scalars at every path shorter than
`b` and zero at the others, with identity restrictions between the nonzero
values. Everything is a restriction of the element 1 over the trivial path,
so an idempotent endomorphism is zero or the identity. Restriction along a
path of length m shortens b by m. Two bounds b and c with b < c are
distinguished by a path of length b. The loop is the smallest example.

Among the orientations of a cycle the condition fails exactly for the two
directed ones. A cycle with another orientation is covered by a line which
runs around it more than once and stops where no edge enters. -/
namespace ToposProof.Representations
open CategoryTheory
open Parallel (Classes)
noncomputable section
variable {K : Type} [Field K] {D : Small.{0}}

section Cut
variable (S : Set D.Obj) (up : ∀ {x y}, D.Hom x y → x ∈ S → y ∈ S)

open Classical in
/-- The constant presheaf of scalars cut off outside a set of objects which
contains the target of each arrow whose source it contains. -/
def cut (K : Type) [Field K] : Linear K D where
  space := {
    obj := fun x => fibre K S x
    res := fun {x _} _ c => ⟨if x ∈ S then c.val else 0, fun h => ite_eq_right h⟩
    identity := fun x c => Subtype.ext (by
      by_cases h : x ∈ S
      · exact ite_eq_left h
      · exact (ite_eq_right h).trans (c.property h).symm)
    compose := fun {x y _} u _ c => Subtype.ext (by
      by_cases h : x ∈ S
      · exact (ite_eq_left h).trans ((ite_eq_left h).trans (ite_eq_left (up u h))).symm
      · exact (ite_eq_right h).trans (ite_eq_right h).symm) }
  group := fun _ => inferInstance
  action := fun _ => inferInstance
  add := fun {x _} _ c d => Subtype.ext (by
    change (if x ∈ S then c.val + d.val else 0) =
      (if x ∈ S then c.val else 0) + (if x ∈ S then d.val else 0)
    split_ifs <;> simp)
  scale := fun {x _} _ a c => Subtype.ext (by
    change (if x ∈ S then a * c.val else 0) = a * (if x ∈ S then c.val else 0)
    split_ifs <;> simp)

variable {S}

theorem cut_finite (x : D.Obj) : Module.Finite K ((cut S up K).space.obj x) :=
  inferInstanceAs (Module.Finite K (fibre K S x))

theorem cut_trivial (t : D.Obj) (into : ∀ x, D.Hom x t) :
    (cut S up K).TrivialIdempotents := by
  intro e he
  by_cases ht : t ∈ S
  · let one (x : D.Obj) (h : x ∈ S) : (cut S up K).space.obj x := ⟨1, fun n => (n h).elim⟩
    let a : K := (e.app t (one t ht)).val
    have value (x) (c : (cut S up K).space.obj x) : (e.app x c).val = c.val * a := by
      by_cases h : x ∈ S
      · have r : (cut S up K).space.res (into x) (one t ht) = one x h :=
          Subtype.ext (ite_eq_left h)
        have n := (congrArg (e.app x) r).symm.trans (e.natural (into x) (one t ht))
        have v : (e.app x (one x h)).val = a :=
          (congrArg Subtype.val n).trans (ite_eq_left h)
        have m : c = c.val • one x h := Subtype.ext (mul_one c.val).symm
        calc (e.app x c).val = (e.app x (c.val • one x h)).val := by rw [← m]
          _ = c.val * a := by rw [map_smul]; exact congrArg (c.val * ·) v
      · rw [(e.app x c).property h, c.property h, zero_mul]
    have idem : a * a = a := by
      have h := congrArg (fun f : cut S up K ⟶ cut S up K => (f.app t (one t ht)).val) he
      exact (value t (e.app t (one t ht))).symm.trans h
    rcases (IsIdempotentElem.iff_eq_zero_or_one (p := a)).mp idem with z | o
    · exact .inl fun x c => Subtype.ext ((value x c).trans (by rw [z, mul_zero]; rfl))
    · exact .inr fun x c => Subtype.ext ((value x c).trans (by rw [o, mul_one]))
  · exact .inl fun x c => Subtype.ext ((e.app x c).property fun h => ht (up (into x) h))

end Cut

section Paths
variable {Q : Type} [Quiver.{0} Q] {i : Q}

/-- The paths to `i` of length less than `b`. -/
def near (i : Q) (b : ℕ) : Set (slice (pathSite Q) i).Obj := {x | Quiver.Path.length x.2 < b}

theorem near_up {b : ℕ} {x y : (slice (pathSite Q) i).Obj} (u : (slice (pathSite Q) i).Hom x y)
    (h : x ∈ near i b) : y ∈ near i b := by
  have e := congrArg Quiver.Path.length u.2
  change (Quiver.Path.comp u.1 y.2).length = _ at e
  rw [Quiver.Path.length_comp] at e
  change Quiver.Path.length x.2 < b at h
  change Quiver.Path.length y.2 < b
  omega

/-- The scalars on these paths, and zero on the longer ones. -/
def short (K : Type) [Field K] (i : Q) (b : ℕ) : Linear K (slice (pathSite Q) i) :=
  cut (near i b) near_up K

theorem short_primitive (b : ℕ) : Primitive (short K i b) := by
  intro j u
  refine cut_trivial (S := {x : (slice (pathSite Q) j).Obj |
    (Quiver.Path.comp x.2 u).length < b}) (fun {x y} v h => ?_) ⟨j, .nil⟩ fun x => ⟨x.2, rfl⟩
  have e := congrArg Quiver.Path.length v.2
  change (Quiver.Path.comp v.1 y.2).length = _ at e
  change (Quiver.Path.comp x.2 u).length < b at h
  change (Quiver.Path.comp y.2 u).length < b
  rw [Quiver.Path.length_comp] at e h ⊢
  omega

theorem short_unique {b c : ℕ} {k : Q} (p : Quiver.Path k i) (hb : b ≤ p.length)
    (hc : p.length < c) (d : short (Q := Q) K i b ≅ short K i c) : False := by
  let x : (short K i c).space.obj ⟨k, p⟩ := ⟨1, fun n => (n hc).elim⟩
  have z : d.inv.app ⟨k, p⟩ x = 0 :=
    Subtype.ext ((d.inv.app ⟨k, p⟩ x).property (Nat.not_lt.mpr hb))
  have e : d.hom.app ⟨k, p⟩ (d.inv.app ⟨k, p⟩ x) = x :=
    congrArg (fun f : short K i c ⟶ short K i c => f.app ⟨k, p⟩ x) d.inv_hom_id
  rw [z, map_zero] at e
  exact one_ne_zero (congrArg Subtype.val e).symm

/-- A long path has final pieces of each smaller length. -/
theorem final_piece {k : Q} (p : Quiver.Path k i) :
    ∀ m ≤ p.length, ∃ (j : Q) (q : Quiver.Path j i), q.length = m := by
  induction p with
  | nil => exact fun m h => ⟨_, .nil, (Nat.le_zero.mp h).symm⟩
  | cons p a ih =>
    rintro (_ | m) h
    · exact ⟨_, .nil, rfl⟩
    · obtain ⟨j, q, e⟩ := ih m (Nat.le_of_succ_le_succ h)
      exact ⟨j, q.cons a, congrArg Nat.succ e⟩

/-- No finite bound exists when the paths to some vertex have unbounded length. -/
theorem long_unbounded (K : Type) [Field K] (i : Q)
    (long : ∀ m, ∃ (k : Q) (p : Quiver.Path k i), m ≤ p.length) :
    ¬ BoundedClasses K (pathSite Q) := by
  rintro ⟨n, h⟩
  obtain ⟨c, _, cov⟩ := h i
  have code (b : ℕ) := cov i (.nil : Quiver.Path i i) (short K i b)
    (cut_finite near_up) (short_primitive b)
  choose f iso using code
  obtain ⟨a, b, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have clash {a b : ℕ} (lt : a < b) (e : f a = f b) : False := by
    obtain ⟨u⟩ := iso a
    obtain ⟨v⟩ := iso b
    obtain ⟨k, p, hp⟩ := long a
    obtain ⟨j, q, hq⟩ := final_piece p a hp
    exact short_unique q hq.ge (hq.trans_lt lt)
      (u ≪≫ eqToIso (by rw [e]) ≪≫ v.symm)
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact clash lt e
  · exact clash lt e.symm

/-- A closed path which is not trivial excludes every bound. -/
theorem closed_unbounded (K : Type) [Field K] (p : Quiver.Path i i) (h : 0 < p.length) :
    ¬ BoundedClasses K (pathSite Q) := by
  refine long_unbounded K i fun m => ?_
  induction m with
  | zero => exact ⟨i, .nil, le_rfl⟩
  | succ m ih =>
    obtain ⟨k, q, hq⟩ := ih
    exact ⟨k, q.comp p, by rw [Quiver.Path.length_comp]; omega⟩

end Paths

/-- The edge of the loop. -/
def loopEdge : Quiver.Hom (V := Cycle true []) (Line.head []) (Line.head []) :=
  Sum.inr ⟨rfl, rfl⟩

/-- For the loop the internal condition fails and the type is infinite. -/
theorem loop_agrees (K : Type) [Field K] :
    ¬ BoundedClasses K (pathSite (Cycle true [])) ∧ Infinite (Classes K (Cycle true [])) :=
  ⟨closed_unbounded K (Quiver.Path.nil.cons loopEdge) Nat.one_pos, cycle_infinite K true []⟩

/-! ### Positions on a line -/

namespace Line

/-- The number of vertices before a given one. -/
def place : (o : List Bool) → Line o → ℕ
  | [], _ => 0
  | _ :: _, none => 0
  | _ :: o, some i => place o i + 1

/-- The vertex at a position. -/
def spot : (o : List Bool) → ℕ → Line o
  | [], _ => ()
  | _ :: _, 0 => none
  | _ :: o, m + 1 => some (spot o m)

theorem place_le : ∀ (o : List Bool) (i : Line o), place o i ≤ o.length
  | [], _ => le_rfl
  | _ :: _, none => Nat.zero_le _
  | _ :: o, some i => Nat.succ_le_succ (place_le o i)

theorem spot_place : ∀ (o : List Bool) (i : Line o), spot o (place o i) = i
  | [], _ => rfl
  | _ :: _, none => rfl
  | _ :: o, some i => congrArg some (spot_place o i)

theorem place_spot : ∀ (o : List Bool) (m : ℕ), m ≤ o.length → place o (spot o m) = m
  | [], _, h => (Nat.le_zero.mp h).symm
  | _ :: _, 0, _ => rfl
  | _ :: o, m + 1, h => congrArg Nat.succ (place_spot o m (Nat.le_of_succ_le_succ h))

theorem place_injective {o : List Bool} {i j : Line o} (h : place o i = place o j) : i = j := by
  rw [← spot_place o i, h, spot_place]

theorem place_head : ∀ o : List Bool, place o (head o) = 0
  | [] => rfl
  | _ :: _ => rfl

theorem place_last : ∀ o : List Bool, place o (last o) = o.length
  | [] => rfl
  | _ :: o => congrArg Nat.succ (place_last o)

theorem edge_neighbours : ∀ (o : List Bool) (i j : Line o), Nonempty (i ⟶ j) ↔
    (o[place o i]? = some true ∧ place o j = place o i + 1) ∨
      (o[place o j]? = some false ∧ place o i = place o j + 1)
  | [], _, _ => ⟨fun ⟨a⟩ => a.elim, by simp⟩
  | _ :: _, none, none => ⟨fun ⟨a⟩ => a.elim, by simp [place]⟩
  | b :: o, none, some j => by
    have h : j = head o ↔ place o j = 0 :=
      ⟨fun h => h ▸ place_head o, fun h => place_injective (h.trans (place_head o).symm)⟩
    have e : Nonempty (Quiver.Hom (V := Line (b :: o)) none (some j)) ↔ b = true ∧ j = head o :=
      ⟨fun ⟨a⟩ => a.down, fun a => ⟨⟨a⟩⟩⟩
    rw [e, h]
    simp [place]
  | b :: o, some i, none => by
    have h : i = head o ↔ place o i = 0 :=
      ⟨fun h => h ▸ place_head o, fun h => place_injective (h.trans (place_head o).symm)⟩
    have e : Nonempty (Quiver.Hom (V := Line (b :: o)) (some i) none) ↔ b = false ∧ i = head o :=
      ⟨fun ⟨a⟩ => a.down, fun a => ⟨⟨a⟩⟩⟩
    rw [e, h]
    simp [place]
  | b :: o, some i, some j => by
    refine (edge_neighbours o i j).trans ?_
    simp [place]

theorem edge_unique : ∀ (o : List Bool) (i j : Line o) (a a' : i ⟶ j), a = a'
  | [], _, _, a, _ => a.elim
  | _ :: _, none, none, a, _ => a.elim
  | _ :: _, none, some _, ⟨_⟩, ⟨_⟩ => rfl
  | _ :: _, some _, none, ⟨_⟩, ⟨_⟩ => rfl
  | _ :: o, some i, some j, a, a' => edge_unique o i j a a'

/-- On a line directed away from the head there is a path to the end. -/
theorem forward : ∀ o : List Bool, (∀ b ∈ o, b = true) → Nonempty (Quiver.Path (head o) (last o))
  | [], _ => ⟨.nil⟩
  | b :: o, h => by
    obtain ⟨p⟩ := forward o fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨(Quiver.Hom.toPath (⟨h b List.mem_cons_self, rfl⟩ : new ⟶ old (head o))).comp
      ((inside b o).mapPath p)⟩

theorem backward : ∀ o : List Bool, (∀ b ∈ o, b = false) → Nonempty (Quiver.Path (last o) (head o))
  | [], _ => ⟨.nil⟩
  | b :: o, h => by
    obtain ⟨p⟩ := backward o fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨((inside b o).mapPath p).cons
      (⟨h b List.mem_cons_self, rfl⟩ : old (head o) ⟶ new)⟩

end Line

/-! ### Cycles -/

namespace Cycle
open Line (place spot)
variable (c : Bool) (o : List Bool)

/-- The orientation of the edge from position t to position t+1, where the
closing edge has the last position. -/
def turn (t : ℕ) : Bool := o.getD t c

/-- The edge at position t runs from i to j. -/
def Joins (t : ℕ) (i j : Line o) : Prop :=
  (turn c o t = true ∧ place o i = t ∧ place o j = (t + 1) % (o.length + 1)) ∨
    (turn c o t = false ∧ place o i = (t + 1) % (o.length + 1) ∧ place o j = t)

theorem turn_closing : turn c o o.length = c := by simp [turn]

theorem turn_line {t : ℕ} (h : t < o.length) (b : Bool) : turn c o t = b ↔ o[t]? = some b := by
  simp [turn, h]

variable {c o}

/-- Whether an edge is the closing one. -/
def closes {i j : Cycle c o} (a : i ⟶ j) : Bool := Sum.isRight (α := Line.Edge o i j) a

theorem closes_unique {i j : Cycle c o} {a a' : i ⟶ j} (h : closes a = closes a') : a = a' := by
  match a, a' with
  | .inl a, .inl a' => exact congrArg Sum.inl (Line.edge_unique o i j a a')
  | .inr ⟨_⟩, .inr ⟨_⟩ => rfl
  | .inl _, .inr _ => exact Bool.noConfusion h
  | .inr _, .inl _ => exact Bool.noConfusion h

theorem edge_position {i j : Cycle c o} (a : i ⟶ j) :
    ∃ t ≤ o.length, Joins c o t i j ∧ closes a = decide (t = o.length) := by
  match a with
  | .inl a =>
    have hi := Line.place_le o i
    have hj := Line.place_le o j
    rcases (Line.edge_neighbours o i j).mp ⟨a⟩ with ⟨h, e⟩ | ⟨h, e⟩
    · have lt : place o i < o.length := by omega
      refine ⟨place o i, lt.le, .inl ⟨(turn_line c o lt _).mpr h, rfl, ?_⟩,
        (decide_eq_false lt.ne).symm⟩
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ lt), e]
    · have lt : place o j < o.length := by omega
      refine ⟨place o j, lt.le, .inr ⟨(turn_line c o lt _).mpr h, ?_, rfl⟩,
        (decide_eq_false lt.ne).symm⟩
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ lt), e]
  | .inr ⟨h⟩ =>
    refine ⟨o.length, le_rfl, ?_, (decide_eq_true rfl).symm⟩
    cases c
    · obtain ⟨rfl, rfl⟩ : i = Line.head o ∧ j = Line.last o := h
      exact .inr ⟨turn_closing _ _, by rw [Line.place_head, Nat.mod_self], Line.place_last o⟩
    · obtain ⟨rfl, rfl⟩ : i = Line.last o ∧ j = Line.head o := h
      exact .inl ⟨turn_closing _ _, Line.place_last o, by rw [Line.place_head, Nat.mod_self]⟩

theorem edge_at {t : ℕ} (ht : t ≤ o.length) {i j : Cycle c o} (h : Joins c o t i j) :
    ∃ a : i ⟶ j, closes a = decide (t = o.length) := by
  rcases ht.lt_or_eq with lt | rfl
  · unfold Joins at h
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ lt), turn_line c o lt, turn_line c o lt] at h
    obtain ⟨a⟩ := (Line.edge_neighbours o i j).mpr (by
      rcases h with ⟨h, rfl, e⟩ | ⟨h, e, rfl⟩
      · exact .inl ⟨h, e⟩
      · exact .inr ⟨h, e⟩)
    exact ⟨.inl a, (decide_eq_false lt.ne).symm⟩
  · unfold Joins at h
    rw [Nat.mod_self, turn_closing] at h
    refine ⟨.inr ⟨?_⟩, (decide_eq_true rfl).symm⟩
    have hd := Line.place_head o
    have la := Line.place_last o
    rcases h with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩
    · exact ⟨Line.place_injective (a.trans la.symm), Line.place_injective (b.trans hd.symm)⟩
    · exact ⟨Line.place_injective (a.trans hd.symm), Line.place_injective (b.trans la.symm)⟩

/-! The line which starts after the edge at position z and has n edges. -/
section Window
variable (c o) (z n : ℕ)

def window : List Bool := (List.range n).map fun m => turn c o ((z + 1 + m) % (o.length + 1))

theorem window_length : (window c o z n).length = n := by simp [window]

theorem window_at {m : ℕ} (h : m < n) :
    (window c o z n)[m]? = some (turn c o ((z + 1 + m) % (o.length + 1))) := by
  simp [window, h]

def wrap (u : Line (window c o z n)) : Cycle c o :=
  spot o ((z + 1 + place _ u) % (o.length + 1))

variable {c o z n}

theorem place_wrap (u : Line (window c o z n)) :
    place o (wrap c o z n u) = (z + 1 + place _ u) % (o.length + 1) :=
  Line.place_spot o _ (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))

theorem window_edge {u w : Line (window c o z n)} (a : u ⟶ w) :
    (place _ u < n ∧ place _ w = place _ u + 1 ∧
        turn c o ((z + 1 + place _ u) % (o.length + 1)) = true) ∨
      (place _ w < n ∧ place _ u = place _ w + 1 ∧
        turn c o ((z + 1 + place _ w) % (o.length + 1)) = false) := by
  have hu := (Line.place_le _ u).trans_eq (window_length c o z n)
  have hw := (Line.place_le _ w).trans_eq (window_length c o z n)
  rcases (Line.edge_neighbours _ u w).mp ⟨a⟩ with ⟨h, e⟩ | ⟨h, e⟩
  · have lt : place _ u < n := by omega
    rw [window_at c o z n lt] at h
    exact .inl ⟨lt, e, Option.some.inj h⟩
  · have lt : place _ w < n := by omega
    rw [window_at c o z n lt] at h
    exact .inr ⟨lt, e, Option.some.inj h⟩

theorem wrap_edge {u w : Line (window c o z n)} (a : u ⟶ w) :
    ∃ e : wrap c o z n u ⟶ wrap c o z n w, closes e =
      decide ((z + 1 + min (place _ u) (place _ w)) % (o.length + 1) = o.length) := by
  refine edge_at (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))) ?_
  unfold Joins
  rw [place_wrap, place_wrap, Nat.mod_add_mod]
  rcases window_edge a with ⟨_, e, h⟩ | ⟨_, e, h⟩
  · rw [min_eq_left (by omega), e]
    exact .inl ⟨h, rfl, rfl⟩
  · rw [min_eq_right (by omega), e]
    exact .inr ⟨h, rfl, rfl⟩

variable (c o z n) in
def around : Line (window c o z n) ⥤q Cycle c o where
  obj := wrap c o z n
  map a := (wrap_edge a).choose

/-- Two edges into a vertex of the line which come from different sides have
different images, as long as the cycle is not a loop. -/
theorem around_sides (long : 0 < o.length) {u u' w : Line (window c o z n)} (a : u ⟶ w)
    (a' : u' ⟶ w) (hu : place _ w = place _ u + 1) (hu' : place _ u' = place _ w + 1)
    (e : (around c o z n).costar w ⟨u, a⟩ = (around c o z n).costar w ⟨u', a'⟩) : False := by
  have v : place o (wrap c o z n u) = place o (wrap c o z n u') :=
    congrArg (fun x : Quiver.Costar (wrap c o z n w) => place o x.1) e
  have t : closes ((around c o z n).map a) = closes ((around c o z n).map a') :=
    congrArg (fun x : Quiver.Costar (wrap c o z n w) => closes x.2) e
  replace t := (wrap_edge a).choose_spec.symm.trans (t.trans (wrap_edge a').choose_spec)
  rw [min_eq_left (by omega),
    min_eq_right (by omega), decide_eq_decide, hu] at t
  rw [place_wrap, place_wrap, hu', hu] at v
  have two := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).mp v)
  have one : o.length = 1 := by omega
  rw [one] at t
  omega

theorem around_lifts (long : 0 < o.length) (first : turn c o (z % (o.length + 1)) = false)
    (stop : turn c o ((z + 1 + n) % (o.length + 1)) = true) (w : Line (window c o z n)) :
    Function.Bijective ((around c o z n).costar w) := by
  constructor
  · rintro ⟨u, a⟩ ⟨u', a'⟩ e
    have same (h : place _ u = place _ u') : (⟨u, a⟩ : Quiver.Costar w) = ⟨u', a'⟩ := by
      obtain rfl := Line.place_injective h
      rw [Line.edge_unique _ _ _ a a']
    rcases window_edge a with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
      rcases window_edge a' with ⟨_, h', _⟩ | ⟨_, h', _⟩
    · exact same (by omega)
    · exact (around_sides long a a' h h' e).elim
    · exact (around_sides long a' a h' h e.symm).elim
    · exact same (by omega)
  · rintro ⟨k, e⟩
    -- It is enough to find an edge of the line at the same position.
    have found (u : Line (window c o z n)) (t : ℕ) (a : u ⟶ w)
        (ht : (z + 1 + min (place _ u) (place _ w)) % (o.length + 1) = t)
        (hk : place o k = place o (wrap c o z n u)) (he : closes e = decide (t = o.length)) :
        ∃ x, (around c o z n).costar w x = ⟨k, e⟩ := by
      obtain rfl := Line.place_injective hk
      refine ⟨⟨u, a⟩, congrArg (Sigma.mk (wrap c o z n u)) (closes_unique ?_)⟩
      refine (wrap_edge a).choose_spec.trans (Eq.trans ?_ he.symm)
      rw [ht]
    have hw := (Line.place_le _ w).trans_eq (window_length c o z n)
    obtain ⟨t, ht, j, he⟩ := edge_position e
    have at_w : place o ((around c o z n).obj w) = (z + 1 + place _ w) % (o.length + 1) := place_wrap w
    unfold Joins at j
    rw [at_w] at j
    rcases j with ⟨h, hk, m⟩ | ⟨h, hk, m⟩
    · have back {x : ℕ} (e : (x + 1) % (o.length + 1) = (t + 1) % (o.length + 1)) :
          x % (o.length + 1) = t :=
        (show x % _ = t % _ from Nat.ModEq.add_right_cancel' 1 e).trans
          (Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht))
      rcases hq : place _ w with _ | q
      · rw [hq] at m
        rw [back m, h] at first
        exact Bool.noConfusion first
      · rw [hq] at m
        have r := back (x := z + 1 + q) m
        have hu : place _ (spot (window c o z n) q) = q :=
          Line.place_spot _ _ (by rw [window_length]; omega)
        obtain ⟨a⟩ := (Line.edge_neighbours _ (spot (window c o z n) q) w).mpr
          (.inl ⟨by rw [hu, window_at c o z n (by omega), r, h], by rw [hu, hq]⟩)
        refine found _ t a ?_ ?_ he
        · rw [hu, hq, min_eq_left (Nat.le_succ q), r]
        · rw [place_wrap, hu, r, hk]
    · have lt : place _ w < n := by
        refine lt_of_le_of_ne hw fun h' => ?_
        rw [h'] at m
        rw [m, h] at stop
        exact Bool.noConfusion stop
      have hu : place _ (spot (window c o z n) (place _ w + 1)) = place _ w + 1 :=
        Line.place_spot _ _ (by rw [window_length]; omega)
      obtain ⟨a⟩ := (Line.edge_neighbours _ (spot (window c o z n) (place _ w + 1)) w).mpr
        (.inr ⟨by rw [window_at c o z n lt, m, h], hu⟩)
      refine found _ t a ?_ ?_ he
      · rw [hu, min_eq_right (Nat.le_succ _), m]
      · rw [place_wrap, hu, hk, ← m, Nat.mod_add_mod, Nat.add_assoc]

theorem around_onto (hz : z ≤ o.length) (hn : o.length + o.length ≤ z + n) :
    Function.Surjective (around c o z n).obj := by
  intro k
  have hk := Line.place_le o k
  refine ⟨spot _ (place o k + (o.length - z)), Line.place_injective ?_⟩
  refine (place_wrap _).trans ?_
  rw [Line.place_spot _ _ (by rw [window_length]; omega)]
  rw [show z + 1 + (place o k + (o.length - z)) = place o k + (o.length + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]

end Window

/-- A cycle whose edges do not all point the same way around satisfies the
internal condition. -/
theorem bounded (K : Type) [Field K] (h : ∃ b ∈ o, b ≠ c) :
    BoundedClasses K (pathSite (Cycle c o)) := by
  obtain ⟨b, hb, ne⟩ := h
  obtain ⟨t, lt, ht⟩ := List.getElem_of_mem hb
  have ht : turn c o t = b := by simp [turn, lt, ht]
  have both (d : Bool) : ∃ t ≤ o.length, turn c o t = d := by
    by_cases e : d = c
    · exact ⟨o.length, le_rfl, (turn_closing c o).trans e.symm⟩
    · refine ⟨t, lt.le, ht.trans ?_⟩
      cases b <;> cases c <;> cases d <;> simp_all
  obtain ⟨z, hz, first⟩ := both false
  obtain ⟨y, hy, stop⟩ := both true
  obtain ⟨n, hn⟩ : ∃ n, z + 1 + n = y + (o.length + 1) + (o.length + 1) :=
    ⟨y + o.length + o.length + 1 - z, by omega⟩
  have first' : turn c o (z % (o.length + 1)) = false := by
    rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hz)]
  have stop' : turn c o ((z + 1 + n) % (o.length + 1)) = true := by
    rw [hn, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hy)]
    exact stop
  exact cover_bounded (around_lifts (by omega) first' stop') (around_onto hz (by omega))
    (line_agrees K _).1

/-- The line without the closing edge. -/
def part (c : Bool) (o : List Bool) : Line o ⥤q Cycle c o := ⟨id, fun a => Sum.inl a⟩

theorem directed (K : Type) [Field K] (h : ∀ b ∈ o, b = c) :
    ¬ BoundedClasses K (pathSite (Cycle c o)) := by
  cases c
  · obtain ⟨p⟩ := Line.backward o h
    exact closed_unbounded K (Quiver.Path.cons ((part false o).mapPath p)
      (Sum.inr ⟨rfl, rfl⟩ : Edge false o (Line.head o) (Line.last o))) (Nat.succ_pos _)
  · obtain ⟨p⟩ := Line.forward o h
    exact closed_unbounded K (Quiver.Path.cons ((part true o).mapPath p)
      (Sum.inr ⟨rfl, rfl⟩ : Edge true o (Line.last o) (Line.head o))) (Nat.succ_pos _)

end Cycle

/-- For a cycle the internal condition says that the orientation is not one
of the two directed ones. The number of classes is infinite in every case. -/
theorem cycle_bounded_iff (K : Type) [Field K] (c : Bool) (o : List Bool) :
    BoundedClasses K (pathSite (Cycle c o)) ↔ ∃ b ∈ o, b ≠ c := by
  refine ⟨fun h => ?_, Cycle.bounded K⟩
  by_contra n
  push Not at n
  exact Cycle.directed K n h

#print axioms long_unbounded
#print axioms loop_agrees
#print axioms cycle_bounded_iff
end
end ToposProof.Representations
