import metatheory.Varint

/-! TPW/2. After the magic and version, an independently fixed identity
is carried as a counted list of natural numbers. The reader compares
the complete identity and a separately supplied typed statement. -/
namespace ToposProof.Wire.Wide
open Base
universe u v

abbrev Identity := List Nat

def body (q : Statement) (d : Deriv q.premises q.goal) (tail : Bytes) : Bytes :=
  putMany putTy q.context (putMany putTerm q.premises (putTerm q.goal (putProof d tail)))

def tokens (key : Identity) (q : Statement) (d : Deriv q.premises q.goal)
    (tail : Bytes) : Bytes :=
  84 :: 80 :: 2 :: key.length :: (key ++ body q d tail)

def encode (key : Identity) (q : Statement) (d : Deriv q.premises q.goal) : Bytes :=
  Varint.pack (tokens key q d [])

def parse (key : Identity) (q : Statement) : Bytes → Option (Deriv q.premises q.goal)
  | 84 :: 80 :: 2 :: n :: rest =>
    if rest.take n = key ∧ n = key.length then
      decodeWith word 2 q (84 :: 80 :: 2 :: rest.drop n)
    else none
  | _ => none

def decode (key : Identity) (q : Statement) (bs : Bytes) :
    Option (Deriv q.premises q.goal) := do
  let xs ← Varint.unpack bs
  let d ← parse key q xs
  if tokens key q d [] = xs then some d else none

variable (key : Identity) (q : Statement) (d : Deriv q.premises q.goal)

theorem octets : Octets (encode key q d) := Varint.bytes _

theorem parse_tokens (tail : Bytes) :
    parse key q (tokens key q d tail) = if tail = [] then some d else none := by
  simp only [tokens, parse, List.take_left, List.drop_left, and_self, ↓reduceIte]
  exact decode_packet 2 q d tail (roomWord _)

theorem roundTrip : decode key q (encode key q d) = some d := by
  unfold decode
  rw [encode, Varint.round, pureOption, parse_tokens]
  simp only [pureOption, ↓reduceIte]

theorem exact_bytes (bs : Bytes) : decode key q bs = some d ↔ encode key q d = bs := by
  constructor
  · unfold decode
    cases he : Varint.unpack bs with
    | none => intro; contradiction
    | some xs =>
      rw [pureOption]
      cases parse key q xs with
      | none => intro; contradiction
      | some t =>
        rw [pureOption]
        split
        next ht =>
          intro h
          cases h
          rw [encode, ht, Varint.canonical _ _ he]
        next => intro; contradiction
  · intro h
    rw [← h, roundTrip]

theorem append_tokens (tail : Bytes) :
    tokens key q d [] ++ tail = tokens key q d tail := by
  have h := packet_append 2 q d tail
  change (84 :: 80 :: 2 :: body q d []) ++ tail = 84 :: 80 :: 2 :: body q d tail at h
  simp only [List.cons_append, List.cons.injEq, true_and] at h
  simp only [tokens, List.cons_append, List.append_assoc, h]

theorem refuse (k : Identity) (t : Statement) (tail : Bytes)
    (bad : tail ≠ [] ∨ key ≠ k ∨ q ≠ t) :
    parse k t (tokens key q d tail) = none := by
  by_cases hk : key = k
  · subst k
    by_cases hq : q = t
    · subst t
      rw [parse_tokens, ite_eq_right (by simpa using bad)]
    · simp only [tokens, parse, List.take_left, List.drop_left, and_self, ↓reduceIte]
      exact different 2 q t d tail (roomWord _) hq
  · simp only [tokens, parse, List.take_left, hk, false_and, ↓reduceIte]

theorem reject (k : Identity) (t : Statement) (extra : Bytes)
    (bad : extra ≠ [] ∨ key ≠ k ∨ q ≠ t) :
    decode k t (encode key q d ++ extra) = none := by
  unfold decode encode
  rw [Varint.readPack]
  cases he : Varint.unpack extra with
  | none => rfl
  | some tail =>
    rw [Option.map_some, pureOption, append_tokens, refuse]
    · rfl
    · rcases bad with ne | h
      · left
        intro eq
        subst tail
        exact ne (Varint.canonical _ _ he).symm
      · exact Or.inr h

theorem wrong (k : Identity) (t : Statement) (ne : key ≠ k ∨ q ≠ t) :
    decode k t (encode key q d) = none := by
  simpa using reject key q d k t [] (Or.inr ne)

theorem trailing (extra : Bytes) (ne : extra ≠ []) :
    decode key q (encode key q d ++ extra) = none :=
  reject key q d key q extra (Or.inl ne)

theorem truncated (k : Identity) (t : Statement) (initial extra : Bytes)
    (ne : extra ≠ []) (h : initial ++ extra = encode key q d) :
    decode k t initial = none := by
  cases e : decode k t initial with
  | none => rfl
  | some y =>
    have disallowed := reject k t y key q extra (Or.inl ne)
    rw [(exact_bytes k t y initial).mp e, h, roundTrip] at disallowed
    contradiction

def accepts (key : Identity) (q : Statement) (bs : Bytes) : Bool :=
  (decode key q bs).isSome

theorem validEncoding (bs : Bytes) :
    accepts key q bs = true ↔ ∃ p, encode key q p = bs := by
  simp only [accepts, Option.isSome_iff_exists, exact_bytes]

section
variable {id : Identity} {s : Statement} {bs : Bytes} {E : Base.{u,v}} [Topos E] {M : Model E}

def checked (ok : accepts id s bs = true) : Deriv s.premises s.goal :=
  (decode id s bs).get ok

theorem sound (ok : accepts id s bs = true) (M : Model E) :
    Included (M.premises s.premises) (M.denote s.goal) :=
  (checked ok).inclusion M

theorem interpret (ok : accepts id s bs = true) (F : M.TheoryModel s.premises) :
    Holds (Model.eval s.goal F.ops) :=
  (checked ok).in_model F

end

#print axioms roundTrip
#print axioms exact_bytes
#print axioms reject
#print axioms truncated
#print axioms validEncoding
#print axioms sound
#print axioms interpret
end ToposProof.Wire.Wide
