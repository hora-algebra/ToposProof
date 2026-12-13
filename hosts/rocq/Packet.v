Require Export Calculus.

Definition Bytes := list nat.
Scheme All for list.
Inductive Tree := Node : nat -> list Tree -> Tree.
Record Raw := packet {
  context : list Tree;
  premises : list Tree;
  goal : Tree;
  proof : Tree
}.
Inductive Kind := IndexK | TyK | TmK | PfK.

Definition args (k : Kind) (tag : nat) : option (list Kind) :=
  match k, tag with
  | IndexK, _ => Some nil
  | TyK, 0 | TmK, 0 | PfK, 0 => Some (IndexK :: nil)
  | TyK, 1 | TyK, 2 => Some nil
  | TyK, 3 | TyK, 4 => Some (TyK :: TyK :: nil)
  | TmK, 1 | TmK, 2 | TmK, 3 => Some nil
  | TmK, 4 | TmK, 5 => Some (TmK :: nil)
  | TmK, 6 | TmK, 7 | TmK, 8 | TmK, 9 | TmK, 10 | TmK, 11 => Some (TmK :: TmK :: nil)
  | TmK, 12 | TmK, 13 | TmK, 14 => Some (TyK :: TmK :: nil)
  | PfK, 1 | PfK, 15 | PfK, 17 | PfK, 18 | PfK, 19 | PfK, 20 => Some nil
  | PfK, 2 | PfK, 3 | PfK, 8 | PfK, 9 | PfK, 11 | PfK, 21 => Some (PfK :: nil)
  | PfK, 4 | PfK, 14 => Some (TmK :: PfK :: PfK :: nil)
  | PfK, 5 | PfK, 22 => Some (PfK :: PfK :: nil)
  | PfK, 6 | PfK, 7 | PfK, 13 => Some (TmK :: PfK :: nil)
  | PfK, 10 => Some (TmK :: PfK :: PfK :: PfK :: nil)
  | PfK, 12 => Some (TmK :: TmK :: PfK :: nil)
  | PfK, 16 => Some (TmK :: TmK :: TmK :: PfK :: PfK :: nil)
  | _, _ => None
  end.

Definition Parser (A : Type) := Bytes -> option (A * Bytes).
Definition pure {A} (x : A) : Parser A := fun bs => Some (x, bs).
Definition fail {A} : Parser A := fun _ => None.
Definition bind {A B} (f : Parser A) (g : A -> Parser B) : Parser B :=
  fun bs => match f bs with
            | Some (x, rest) => g x rest
            | None => None
            end.

Notation "x <- p ;; q" := (bind p (fun x => q))
  (at level 100, p at next level, right associativity).

Definition byte : Parser nat :=
  fun bs => match bs with
            | nil => None
            | n :: rest => if Nat.ltb n 256 then Some (n, rest) else None
            end.

Fixpoint many (f : Kind -> Parser Tree) (ks : list Kind) : Parser (list Tree) :=
  match ks with
  | nil => pure nil
  | k :: rest => x <- f k ;; xs <- many f rest ;; pure (x :: xs)
  end.

Fixpoint parse (n : nat) (k : Kind) : Parser Tree :=
  match n with
  | O => fail
  | S m => op <- byte ;;
           match args k op with
           | None => fail
           | Some ks => xs <- many (parse m) ks ;; pure (Node op xs)
           end
  end.

Fixpoint rep (n : nat) (k : Kind) : list Kind :=
  match n with
  | O => nil
  | S m => k :: rep m k
  end.

Definition read (n : nat) : Parser Raw :=
  c <- byte ;;
  g <- many (parse n) (rep c TyK) ;;
  a <- byte ;;
  h <- many (parse n) (rep a TmK) ;;
  p <- parse n TmK ;;
  d <- parse n PfK ;;
  pure (packet g h p d).

Definition decode (bs : Bytes) : option Raw :=
  match bs with
  | 84 :: 80 :: 1 :: rest =>
    match read (length rest) rest with
    | Some (r, nil) => Some r
    | _ => None
    end
  | _ => None
  end.
