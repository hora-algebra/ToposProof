import metatheory.Description

/-! A second path for large packets. Instead of reducing the parser over an
entire proof, check a typed witness and compute its TPW/1 erasure. A caller
must supply the same explicit sequent and every octet of the packet. -/
namespace ToposProof.Wire
open Base Model

abbrev Writer := Bytes → Bytes

def putTy : Ty → Writer
  | .atom i => fun t => 0 :: i :: t
  | .one => fun t => 1 :: t
  | .prop => fun t => 2 :: t
  | .prod a b => fun t => 3 :: putTy a (putTy b t)
  | .arr a b => fun t => 4 :: putTy a (putTy b t)

def indexOf : {g : Ctx} → {a : Ty} → Var g a → Nat
  | _, _, .z => 0
  | _, _, .s v => indexOf v + 1

def putTerm : {g : Ctx} → {a : Ty} → Tm g a → Writer
  | _, _, .var v => fun t => 0 :: indexOf v :: t
  | _, _, .lit .unit => fun t => 1 :: t
  | _, _, .lit .top => fun t => 2 :: t
  | _, _, .lit .bot => fun t => 3 :: t
  | _, _, .un .fst x => fun t => 4 :: putTerm x t
  | _, _, .un .snd x => fun t => 5 :: putTerm x t
  | _, _, .bin .pair x y => fun t => 6 :: putTerm x (putTerm y t)
  | _, _, .bin .app x y => fun t => 7 :: putTerm x (putTerm y t)
  | _, _, .bin .eq x y => fun t => 8 :: putTerm x (putTerm y t)
  | _, _, .bin .conj x y => fun t => 9 :: putTerm x (putTerm y t)
  | _, _, .bin .disj x y => fun t => 10 :: putTerm x (putTerm y t)
  | _, _, .bin .imp x y => fun t => 11 :: putTerm x (putTerm y t)
  | _, _, .bind (.lam (a := a)) p => fun t => 12 :: putTy a (putTerm p t)
  | _, _, .bind (.all (a := a)) p => fun t => 13 :: putTy a (putTerm p t)
  | _, _, .bind (.ex (a := a)) p => fun t => 14 :: putTy a (putTerm p t)

def putProof : {g : Ctx} → {H : Hyps g} → {p : Form g} → Deriv H p → Writer
  | _, _, _, .hyp n _ => fun t => 0 :: n :: t
  | _, _, _, .truth => fun t => 1 :: t
  | _, _, _, .absurd d => fun t => 2 :: putProof d t
  | _, _, _, .intro d => fun t => 3 :: putProof d t
  | _, _, _, .mp (p := p) d e => fun t => 4 :: putTerm p (putProof d (putProof e t))
  | _, _, _, .both d e => fun t => 5 :: putProof d (putProof e t)
  | _, _, _, .first (q := q) d => fun t => 6 :: putTerm q (putProof d t)
  | _, _, _, .second (p := p) d => fun t => 7 :: putTerm p (putProof d t)
  | _, _, _, .left d => fun t => 8 :: putProof d t
  | _, _, _, .right d => fun t => 9 :: putProof d t
  | _, _, _, .cases (p := p) (q := q) d e f =>
    fun t => 10 :: putTerm (.bin .disj p q) (putProof d (putProof e (putProof f t)))
  | _, _, _, .gen d => fun t => 11 :: putProof d t
  | _, _, _, .inst (p := p) x d => fun t =>
    12 :: putTerm (.bind .all p) (putTerm x (putProof d t))
  | _, _, _, .witness x d => fun t => 13 :: putTerm x (putProof d t)
  | _, _, _, .unpack (p := p) d e => fun t =>
    14 :: putTerm (.bind .ex p) (putProof d (putProof e t))
  | _, _, _, .refl => fun t => 15 :: t
  | _, _, _, .rewrite (x := x) (y := y) p d e => fun t =>
    16 :: putTerm x (putTerm y (putTerm p (putProof d (putProof e t))))
  | _, _, _, .beta => fun t => 17 :: t
  | _, _, _, .projL | _, _, _, .projR => fun t => 18 :: t
  | _, _, _, .eta => fun t => 19 :: t
  | _, _, _, .unique => fun t => 20 :: t
  | _, _, _, .ext d => fun t => 21 :: putProof d t
  | _, _, _, .iff d e => fun t => 22 :: putProof d (putProof e t)

def putMany (f : α → Writer) (xs : List α) (t : Bytes) : Bytes :=
  xs.length :: xs.foldr f t

def putHeader (s : Statement) (t : Bytes) : Bytes :=
  84 :: 80 :: 1 :: putMany putTy s.context
    (putMany putTerm s.premises (putTerm s.goal t))

structure Witness (s : Statement) (bs : Bytes) where
  proof : Deriv s.premises s.goal
  same : putHeader s (putProof proof []) = bs

namespace Witness
universe u v
variable {s : Statement} {bs : Bytes} {E : Base.{u,v}} [Topos E] {M : Model E}

theorem valid (w : Witness s bs) (M : Model E) :
    Included (M.premises s.premises) (M.denote s.goal) :=
  w.proof.inclusion M

theorem interpreted (w : Witness s bs) (F : M.TheoryModel s.premises) :
    Holds (eval s.goal F.ops) := w.proof.in_model F

theorem reduced (w : Witness s bs) (instances : List (Ty × Ty))
    (F : M.TheoryModel (remaining instances s.premises)) :
    Holds (eval s.goal F.ops) :=
  w.proof.in_model (M := M) ⟨F.ops, restore instances _ F.laws⟩

#print axioms valid
#print axioms reduced
end Witness
end ToposProof.Wire
