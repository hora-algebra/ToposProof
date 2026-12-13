Require Export ToposSoundness.
Set Universe Polymorphism.

Definition Bytes := list nat.
Definition appendBytes (xs ys : Bytes) : Bytes := xs ++ ys.
Inductive Mode : Type := Small | Wide (key : Bytes).

Fixpoint octets (bs : Bytes) : bool :=
  match bs with
  | nil => true
  | b :: tail => if Nat.ltb b 256 then octets tail else false
  end.

(* A continuation must have a nonzero high part, so only the shortest
   unsigned LEB128 representation of each token is accepted. *)
Fixpoint readNumbers (bs : Bytes) : option Bytes :=
  match bs with
  | nil => Some nil
  | b :: tail =>
    match readNumbers tail with
    | None => None
    | Some xs =>
      if Nat.ltb b 128 then Some (b :: xs)
      else if Nat.ltb b 256 then
        match xs with
        | S k :: rest => Some ((b - 128 + 128 * S k) :: rest)
        | _ => None
        end
      else None
    end
  end.

Definition stream (mode : Mode) (bs : Bytes) : option Bytes :=
  match mode with
  | Small => if octets bs then Some bs else None
  | Wide _ => readNumbers bs
  end.

Fixpoint varNo {G a} (v : Var G a) : nat :=
  match v with VZ => 0 | VS j => S (varNo j) end.

Fixpoint hypNo {G} {p : Fm G} {H} (v : Member p H) : nat :=
  match v with Here => 0 | There j => S (hypNo j) end.

Fixpoint typeCode (a : Ty) (s : Bytes) : Bytes :=
  match a with
  | TAtom n => 0 :: n :: s
  | TOne => 1 :: s
  | TProp => 2 :: s
  | TProd x y => 3 :: typeCode x (typeCode y s)
  | TArr x y => 4 :: typeCode x (typeCode y s)
  end.

Fixpoint term {G a} (t : Tm G a) (s : Bytes) : Bytes :=
  match t with
  | VarT j => 0 :: varNo j :: s
  | UnitT => 1 :: s
  | TopF => 2 :: s
  | BotF => 3 :: s
  | FstT x => 4 :: term x s
  | SndT x => 5 :: term x s
  | PairT x y => 6 :: term x (term y s)
  | AppT x y => 7 :: term x (term y s)
  | EqF x y => 8 :: term x (term y s)
  | AndF p q => 9 :: term p (term q s)
  | OrF p q => 10 :: term p (term q s)
  | ImpF p q => 11 :: term p (term q s)
  | @LamT _ a _ t => 12 :: typeCode a (term t s)
  | @AllF _ a p => 13 :: typeCode a (term p s)
  | @ExF _ a p => 14 :: typeCode a (term p s)
  end.

Fixpoint proof {G H p} (d : @Deriv G H p) (s : Bytes) : Bytes :=
  match d with
  | DHyp i => 0 :: hypNo i :: s
  | DTruth => 1 :: s
  | DAbsurd d => 2 :: proof d s
  | DIntro d => 3 :: proof d s
  | @DMp _ _ x _ d e => 4 :: term x (proof d (proof e s))
  | DBoth d e => 5 :: proof d (proof e s)
  | @DFirst _ _ _ q d => 6 :: term q (proof d s)
  | @DSecond _ _ p _ d => 7 :: term p (proof d s)
  | DLeft d => 8 :: proof d s
  | DRight d => 9 :: proof d s
  | @DCases _ _ p q _ d l r => 10 :: term (OrF p q) (proof d (proof l (proof r s)))
  | DGen d => 11 :: proof d s
  | DInst p x d => 12 :: term (AllF p) (term x (proof d s))
  | DWitness x d => 13 :: term x (proof d s)
  | @DUnpack _ _ _ p _ d e => 14 :: term (ExF p) (proof d (proof e s))
  | DSame => 15 :: s
  | @DTransport _ _ _ x y p d e =>
    16 :: term x (term y (term p (proof d (proof e s))))
  | DBeta => 17 :: s
  | DProjL => 18 :: s
  | DProjR => 18 :: s
  | DEta => 19 :: s
  | DUnit => 20 :: s
  | DExt d => 21 :: proof d s
  | DEquiv d e => 22 :: proof d (proof e s)
  end.

Fixpoint put {A : Type} (f : A -> Bytes -> Bytes) (xs : list A) (s : Bytes) : Bytes :=
  match xs with nil => s | x :: rest => f x (put f rest s) end.

Definition many {A : Type} (f : A -> Bytes -> Bytes) (xs : list A) (s : Bytes) : Bytes :=
  length xs :: put f xs s.

Definition frame (m : Mode) (s : Bytes) : Bytes :=
  match m with
  | Small => 84 :: 80 :: 1 :: s
  | Wide key => 84 :: 80 :: 2 :: length key :: (key ++ s)
  end.

Definition erase {G H p} (m : Mode) (d : @Deriv G H p) : Bytes :=
  frame m (many typeCode G (many term H (term p (proof d nil)))).

Record Accept (m : Mode) (bytes : Bytes) {G} (H : list (Fm G)) (p : Fm G) := checked {
  derivation : Deriv H p;
  matches : stream m bytes = Some (erase m derivation)
}.
Arguments checked {m bytes G H p}.
Arguments derivation {m bytes G H p}.

Section Interpretation.
Context {m bytes G H p} (c : @Accept m bytes G H p)
        {E : Base} {T : Topos E} (atoms : nat -> Ob E).

Definition semantic : Entails atoms H p := sound atoms (derivation c).
Definition valid : Included (premises atoms H) (denote atoms p) :=
  inclusion atoms (derivation c).
Definition interpreted (M : TheoryModel atoms H) :
    Holds (val atoms p (operations atoms H M)) :=
  interpret atoms (derivation c) M.
End Interpretation.

Print Assumptions semantic.
Print Assumptions valid.
Print Assumptions interpreted.
