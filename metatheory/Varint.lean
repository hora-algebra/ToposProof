import metatheory.RoundHeader

/-! Canonical unsigned base-128 groups. A continuation byte needs a
strictly positive high part. This excludes truncated and overlong
integers. No machine-word bound is imposed on a token. -/
namespace ToposProof.Wire.Varint
abbrev Stream := List Nat

def digits (n : Nat) : Bytes :=
  if n < 128 then [n] else (128 + n % 128) :: digits (n / 128)
termination_by n
decreasing_by omega

def pack : Stream → Bytes
  | [] => []
  | x :: xs => digits x ++ pack xs

def join (b : Nat) (xs : Stream) : Option Stream :=
  if b < 128 then some (b :: xs)
  else if b < 256 then
    match xs with
    | (k+1) :: ys => some ((b - 128 + 128 * (k+1)) :: ys)
    | _ => none
  else none

def unpack : Bytes → Option Stream
  | [] => some []
  | b :: bs => (unpack bs).bind (join b)

theorem join_small (n : Nat) (h : n < 128) (xs : Stream) : join n xs = some (n :: xs) := by
  simp [join, h]

theorem join_large (n : Nat) (h : ¬n < 128) (xs : Stream) :
    join (128 + n % 128) (n / 128 :: xs) = some (n :: xs) := by
  have small : ¬128 + n % 128 < 128 := by omega
  have valid : 128 + n % 128 < 256 := by omega
  unfold join
  rw [ite_eq_right small, ite_eq_left valid]
  cases e : n / 128 with
  | zero => omega
  | succ k =>
    have id : 128 + n % 128 - 128 + 128 * (k+1) = n := by omega
    simp only [id]

theorem readDigits (n : Nat) (tail : Bytes) :
    unpack (digits n ++ tail) = (unpack tail).map (n :: ·) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    next h =>
      rw [List.singleton_append, unpack]
      cases unpack tail <;> first | rfl | simp only [Option.bind_some, join_small _ h, Option.map_some]
    next h =>
      rw [List.cons_append, unpack, ih _ (show n / 128 < n by omega)]
      cases unpack tail <;> first | rfl | simp only [Option.map_some, Option.bind_some, join_large _ h]

theorem readPack (xs : Stream) (tail : Bytes) :
    unpack (pack xs ++ tail) = (unpack tail).map (xs ++ ·) := by
  induction xs with
  | nil => cases e : unpack tail <;> simp [pack, e]
  | cons x xs ih =>
    rw [pack, List.append_assoc, readDigits, ih]
    cases unpack tail <;> rfl

theorem round (xs : Stream) : unpack (pack xs) = some xs := by
  have h := readPack xs []
  simpa only [List.append_nil, unpack, Option.map_some] using h

theorem join_digits (b : Nat) (xs ys : Stream) (h : join b xs = some ys) :
    pack ys = b :: pack xs := by
  unfold join at h
  split at h
  next low =>
    cases h
    rw [pack, digits, ite_eq_left low]
    rfl
  next high =>
    split at h
    next byte =>
      cases xs with
      | nil => contradiction
      | cons k xs =>
        cases k with
        | zero => contradiction
        | succ k =>
          cases h
          let n := b - 128 + 128 * (k + 1)
          have large : ¬n < 128 := by unfold n; omega
          have top : n / 128 = k + 1 := by unfold n; omega
          have low : 128 + n % 128 = b := by unfold n; omega
          rw [pack, digits, ite_eq_right large, low, top, List.cons_append, pack]
    next => contradiction

theorem canonical (bs : Bytes) (xs : Stream) (h : unpack bs = some xs) : pack xs = bs := by
  induction bs generalizing xs with
  | nil => cases h; rfl
  | cons b bs ih =>
    rw [unpack] at h
    cases t : unpack bs with
    | none => rw [t] at h; contradiction
    | some ys =>
      rw [t, Option.bind_some] at h
      rw [join_digits _ _ _ h, ih _ t]

theorem bytes (xs : Stream) : Octets (pack xs) := by
  have all (n : Nat) : Octets (digits n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro b hb
      rw [digits] at hb
      split at hb
      next => rw [List.mem_singleton] at hb; omega
      next => rcases List.mem_cons.mp hb with eq | rest
              · omega
              · exact ih _ (show n / 128 < n by omega) _ rest
  induction xs with
  | nil => simp [Octets, pack]
  | cons n xs ih =>
    intro b hb
    rw [pack, List.mem_append] at hb
    exact hb.elim (all n b) (ih b)

theorem unpack_iff (bs : Bytes) (xs : Stream) : unpack bs = some xs ↔ pack xs = bs :=
  ⟨canonical bs xs, fun eq => eq ▸ round xs⟩

#print axioms round
#print axioms canonical
#print axioms bytes
#print axioms unpack_iff
end ToposProof.Wire.Varint
