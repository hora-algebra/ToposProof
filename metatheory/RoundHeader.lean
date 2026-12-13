import metatheory.RoundProof

/-! Counted contexts, premises, and round trips for complete statements.
For TPW/1 the exact smallness condition is that every emitted number,
including list lengths and all indices, is less than 256. -/
namespace ToposProof.Wire
variable {next : Read Nat} {n b : Nat} {s : Bytes}

theorem Room.rest (h : Room next n (b :: s)) : Room next n s :=
  Room.skip (xs := [b]) h

section
variable {α : Type} (put : α → Writer)
  (skip : ∀ (a : α) {xs}, Room next n (put a xs) → Room next n xs)
  (read : Read α)
  (round : ∀ (a : α) {xs}, Room next n (put a xs) → read (put a xs) = some (a,xs))

include skip in
theorem afterList (l : List α) (h : Room next n (l.foldr put s)) : Room next n s := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih (skip a h)

include skip round in
theorem many_put (l : List α) (h : Room next n (l.foldr put s)) :
    many read l.length (l.foldr put s) = some (l,s) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons] at h
    rw [List.length_cons, List.foldr_cons, many, bindRead, round _ h]
    simp only [Option.bind_some, bindRead, ih (skip _ h), pureRead]

end

def prefixWith (v : Nat) (q : Statement) (t : Bytes) : Bytes :=
  84 :: 80 :: v :: putMany putTy q.context
    (putMany putTerm q.premises (putTerm q.goal t))

theorem header_put (v : Nat) (q : Statement) (h : Room next n (prefixWith v q s)) :
    headerWith next v n (prefixWith v q s) = some (q,s) := by
  unfold prefixWith putMany at h ⊢
  have g := h.rest.rest.rest.rest
  have k := afterList putTy (fun _ _ t => t.afterTy) q.context g
  have t := afterList putTerm (fun _ _ u => u.afterTerm) q.premises k.rest
  have ctx := many_put putTy (fun _ _ u => u.afterTy) (readTyWith next n)
    (fun a _ => readTy_put a) q.context g
  have hyps := many_put putTerm (fun _ _ u => u.afterTerm)
    (formulaWith next n q.context) (fun p _ => formula_put p) q.premises k.rest
  simp only [headerWith, bindRead, h.head, Option.bind_some, h.rest.head, h.rest.rest.head,
    h.rest.rest.rest.head, k.head, ctx, hyps, formula_put q.goal t, pureRead, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]


theorem afterHeader {v : Nat} {q : Statement} (h : Room next n (prefixWith v q s)) :
    Room next n s := by
  unfold prefixWith putMany at h
  have ctx := afterList putTy (fun _ _ t => t.afterTy) q.context h.rest.rest.rest.rest
  have hyps := afterList putTerm (fun _ _ t => t.afterTerm) q.premises ctx.rest
  exact hyps.afterTerm

def packet (v : Nat) (q : Statement) (d : Deriv q.premises q.goal) (tail : Bytes := []) :=
  prefixWith v q (putProof d tail)

theorem packet_append (v : Nat) (q : Statement) (d : Deriv q.premises q.goal) (tail : Bytes) :
    packet v q d [] ++ tail = packet v q d tail := by
  have push {α : Type} (f : α → Writer) (hf : ∀ x s t, f x s ++ t = f x (s ++ t))
      (l : List α) (s : Bytes) : l.foldr f s ++ tail = l.foldr f (s ++ tail) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.foldr_cons, hf, ih, List.foldr_cons]
  simp only [packet, prefixWith, putMany, List.cons_append, push putTy putTy_append,
    push putTerm putTerm_append, putTerm_append, putProof_append, List.nil_append]

theorem pureOption {α β : Type} (x : α) (k : α → Option β) : (some x >>= k) = k x := rfl

theorem decode_packet (v : Nat) (q : Statement) (d : Deriv q.premises q.goal)
    (extra : Bytes) (h : Room next (packet v q d extra).length (packet v q d extra)) :
    decodeWith next v q (packet v q d extra) = if extra = [] then some d else none := by
  unfold packet at h ⊢
  have head := header_put v q h
  have pr := readProof_put d (afterHeader h)
  unfold decodeWith
  cases extra <;> simp only [StateT.run, head, pr, pureOption,
    ↓reduceIte, List.cons_ne_nil] <;> rfl

theorem different (v : Nat) (q t : Statement) (d : Deriv q.premises q.goal)
    (extra : Bytes) (h : Room next (packet v q d extra).length (packet v q d extra))
    (ne : q ≠ t) : decodeWith next v t (packet v q d extra) = none := by
  unfold packet at h ⊢
  have head := header_put v q h
  simp only [decodeWith, StateT.run, head, pureOption, ne, ↓reduceIte]

theorem roundTrip (q : Statement) (d : Deriv q.premises q.goal)
    (h : Octets (putHeader q (putProof d []))) :
    decode q (putHeader q (putProof d [])) = some d :=
  decode_packet 1 q d [] (roomOctet h)

/-- Direct reduction of a long decoder input can be expensive. A typed
tree, exact erasure and a byte check prove the same acceptance judgment. -/
theorem acceptsWitness {q : Statement} {bs : Bytes} (w : Witness q bs)
    (legal : bs.all (fun b => decide (b < 256)) = true) : accepts q bs = true := by
  have bound : Octets bs := by
    intro b hb
    exact of_decide_eq_true (List.all_eq_true.mp legal b hb)
  rw [← w.same] at bound ⊢
  rw [accepts, roundTrip _ _ bound]
  rfl

#print axioms header_put
#print axioms decode_packet
#print axioms different
#print axioms roundTrip
#print axioms acceptsWitness
end ToposProof.Wire
