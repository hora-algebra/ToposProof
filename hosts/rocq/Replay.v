Require Export Semantics Packet.

Definition leaf n := Node n nil.
Definition unary n x := Node n (x :: nil).
Definition binary n x y := Node n (x :: y :: nil).

Fixpoint varNo {G a} (v : Var G a) : nat :=
  match v with
  | VZ => 0
  | VS j => S (varNo j)
  end.

Fixpoint hypNo {G} {p : Fm G} {H} (v : Member p H) : nat :=
  match v with
  | Here => 0
  | There j => S (hypNo j)
  end.

Fixpoint typeTree (a : Ty) : Tree :=
  match a with
  | TAtom n => unary 0 (leaf n)
  | TOne => leaf 1
  | TProd x y => binary 3 (typeTree x) (typeTree y)
  | TArr x y => binary 4 (typeTree x) (typeTree y)
  end.

Fixpoint termTree {G a} (t : Tm G a) : Tree :=
  match t with
  | VarT j => unary 0 (leaf (varNo j))
  | UnitT => leaf 1
  | FstT x => unary 4 (termTree x)
  | SndT x => unary 5 (termTree x)
  | PairT x y => binary 6 (termTree x) (termTree y)
  | AppT x y => binary 7 (termTree x) (termTree y)
  end.

Fixpoint formTree {G} (p : Fm G) : Tree :=
  match p with
  | TopF => leaf 2
  | BotF => leaf 3
  | EqF x y => binary 8 (termTree x) (termTree y)
  | IffF p q => binary 8 (formTree p) (formTree q)
  | AndF p q => binary 9 (formTree p) (formTree q)
  | OrF p q => binary 10 (formTree p) (formTree q)
  | ImpF p q => binary 11 (formTree p) (formTree q)
  | @AllF _ a p => binary 13 (typeTree a) (formTree p)
  | @ExF _ a p => binary 14 (typeTree a) (formTree p)
  end.

Fixpoint proofTree {G H p} (d : @Deriv G H p) : Tree :=
  match d with
  | DHyp i => unary 0 (leaf (hypNo i))
  | DTruth => leaf 1
  | DAbsurd d => unary 2 (proofTree d)
  | DIntro d => unary 3 (proofTree d)
  | @DMp _ _ x _ d e => Node 4 (formTree x :: proofTree d :: proofTree e :: nil)
  | DBoth d e => binary 5 (proofTree d) (proofTree e)
  | @DFirst _ _ _ q d => binary 6 (formTree q) (proofTree d)
  | @DSecond _ _ p _ d => binary 7 (formTree p) (proofTree d)
  | DLeft d => unary 8 (proofTree d)
  | DRight d => unary 9 (proofTree d)
  | @DCases _ _ p q _ d l r =>
    Node 10 (formTree (OrF p q) :: proofTree d :: proofTree l :: proofTree r :: nil)
  | DGen d => unary 11 (proofTree d)
  | DInst p x d => Node 12 (formTree (AllF p) :: termTree x :: proofTree d :: nil)
  | DWitness x d => binary 13 (termTree x) (proofTree d)
  | @DUnpack _ _ _ p _ d e => Node 14 (formTree (ExF p) :: proofTree d :: proofTree e :: nil)
  | DSame => leaf 15
  | @DTransport _ _ _ x y p d e =>
    Node 16 (termTree x :: termTree y :: formTree p :: proofTree d :: proofTree e :: nil)
  | DProjL => leaf 18
  | DProjR => leaf 18
  | DEta => leaf 19
  | DUnit => leaf 20
  | DEquiv d e => binary 22 (proofTree d) (proofTree e)
  end.

Definition erase {G H p} (d : @Deriv G H p) : Raw :=
  packet (map typeTree G) (map formTree H) (formTree p) (proofTree d).

Record Accept (bytes : Bytes) {G} (H : list (Fm G)) (p : Fm G) := checked {
  derivation : Deriv H p;
  matches : decode bytes = Some (erase derivation)
}.
Arguments checked {bytes G H p}.
Arguments derivation {bytes G H p}.

Theorem interpret {bytes G H p} (c : @Accept bytes G H p) (I : nat -> Type)
    (r : Env I G) (law : Satisfies I H r) : TrueAt I p r.
Proof. exact (sound I (derivation c) r law). Qed.
Print Assumptions interpret.
