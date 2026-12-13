import metatheory.Erasure

/-! The parsers consume natural-number tokens. Room tracks the fuel
and all restrictions on the remaining input, including a suffix. -/
namespace ToposProof.Wire
variable {next : Read Nat} {n m b : Nat} {xs ys : Bytes}
  {g : Ctx} {a : Ty} {p : Form g} {H : Hyps g}

structure Room (next : Read Nat) (fuel : Nat) (input : Bytes) : Prop where
  length : input.length ≤ fuel
  legal : ∀ i ∈ input, ∀ tail, next (i :: tail) = some (i, tail)

theorem Room.head (h : Room next n (b :: xs)) : next (b :: xs) = some (b, xs) :=
  h.legal b List.mem_cons_self xs

theorem Room.tail (h : Room next (n + 1) (b :: xs)) : Room next n xs :=
  ⟨Nat.le_of_succ_le_succ h.length, fun i hi => h.legal i (List.mem_cons_of_mem _ hi)⟩

theorem Room.skip (h : Room next n (xs ++ ys)) : Room next n ys := by
  refine ⟨?_, fun i hi => h.legal i (List.mem_append_right _ hi)⟩
  have r := h.length
  rw [List.length_append] at r
  omega

theorem Room.more (h : Room next n xs) (le : n ≤ m) : Room next m xs :=
  ⟨Nat.le_trans h.length le, h.legal⟩

theorem putTy_append (t : Ty) (s u : Bytes) : putTy t s ++ u = putTy t (s ++ u) := by
  induction t generalizing s <;> simp only [putTy, List.cons_append, *]

theorem putTerm_append (t : Tm g a) (s u : Bytes) : putTerm t s ++ u = putTerm t (s ++ u) := by
  induction t generalizing s with
  | var => rfl
  | lit op => cases op <;> rfl
  | un op _ ih => cases op <;> simp only [putTerm, List.cons_append, ih]
  | bin op _ _ ix iy => cases op <;> simp only [putTerm, List.cons_append, ix, iy]
  | bind op _ ih => cases op <;> simp only [putTerm, List.cons_append, putTy_append, ih]

theorem putProof_append (d : Deriv H p) (s u : Bytes) : putProof d s ++ u = putProof d (s ++ u) := by
  induction d generalizing s <;>
    simp only [putProof, List.cons_append, putTerm_append, *]

theorem Room.afterTy (h : Room next n (putTy a xs)) : Room next n xs := by
  apply Room.skip (xs := putTy a [])
  rwa [putTy_append, List.nil_append]

theorem Room.afterTerm {t : Tm g a} (h : Room next n (putTerm t xs)) : Room next n xs := by
  apply Room.skip (xs := putTerm t [])
  rwa [putTerm_append, List.nil_append]

theorem Room.afterProof {d : Deriv H p} (h : Room next n (putProof d xs)) : Room next n xs := by
  apply Room.skip (xs := putProof d [])
  rwa [putProof_append, List.nil_append]

theorem roomWord (bs : Bytes) : Room word bs.length bs :=
  ⟨Nat.le_refl _,fun _ _ _ => rfl⟩

def Octets (bs : Bytes) := ∀ i ∈ bs, i < 256

theorem roomOctet {bs : Bytes} (h : Octets bs) : Room octet bs.length bs :=
  ⟨Nat.le_refl _,fun i hi _ => ite_eq_left (h i hi)⟩

#print axioms putProof_append
#print axioms roomWord
#print axioms roomOctet
end ToposProof.Wire
