(* Typed fragment for predicative TPW/1 replay. Only Corelib is required. *)
From Corelib Require Export Lists.ListDef.
Open Scope list_scope.

Inductive Ty : Type :=
| TAtom : nat -> Ty
| TOne : Ty
| TProd : Ty -> Ty -> Ty
| TArr : Ty -> Ty -> Ty.
Definition Ctx := list Ty.

Inductive Var : Ctx -> Ty -> Type :=
| VZ {G a} : Var (a :: G) a
| VS {G a b} : Var G a -> Var (b :: G) a.

(* Dependent case distinction at a nonempty context, by ordinary elimination. *)
Definition casesV {G a} (P : forall b, Var (a :: G) b -> Type)
    (z : P a VZ) (s : forall b (i : Var G b), P b (VS i))
    b (v : Var (a :: G) b) : P b v :=
  match v as w in Var g t return
    match g as g' return Var g' t -> Type with
    | nil => fun _ => unit
    | h :: r => fun u => forall Q : forall c, Var (h :: r) c -> Type,
        Q h VZ -> (forall c (j : Var r c), Q c (VS j)) -> Q t u
    end w
  with
  | VZ => fun _ e _ => e
  | VS i => fun _ _ f => f _ i
  end P z s.

Inductive Tm (G : Ctx) : Ty -> Type :=
| VarT {a} : Var G a -> Tm G a
| UnitT : Tm G TOne
| PairT {a b} : Tm G a -> Tm G b -> Tm G (TProd a b)
| FstT {a b} : Tm G (TProd a b) -> Tm G a
| SndT {a b} : Tm G (TProd a b) -> Tm G b
| AppT {a b} : Tm G (TArr a b) -> Tm G a -> Tm G b.
Arguments VarT {G a}.
Arguments UnitT {G}.
Arguments PairT {G a b}.
Arguments FstT {G a b}.
Arguments SndT {G a b}.
Arguments AppT {G a b}.

Inductive Fm (G : Ctx) : Type :=
| TopF : Fm G
| BotF : Fm G
| EqF {a} : Tm G a -> Tm G a -> Fm G
| AndF : Fm G -> Fm G -> Fm G
| OrF : Fm G -> Fm G -> Fm G
| ImpF : Fm G -> Fm G -> Fm G
| IffF : Fm G -> Fm G -> Fm G
| AllF {a} : Fm (a :: G) -> Fm G
| ExF {a} : Fm (a :: G) -> Fm G.
Arguments TopF {G}.
Arguments BotF {G}.
Arguments EqF {G a}.
Arguments AndF {G}.
Arguments OrF {G}.
Arguments ImpF {G}.
Arguments IffF {G}.
Arguments AllF {G a}.
Arguments ExF {G a}.

Definition Sub (G D : Ctx) := forall a, Var G a -> Tm D a.
Fixpoint subT {G D a} (s : Sub G D) (t : Tm G a) : Tm D a :=
  match t with
  | VarT j => s _ j
  | UnitT => UnitT
  | PairT x y => PairT (subT s x) (subT s y)
  | FstT x => FstT (subT s x)
  | SndT x => SndT (subT s x)
  | AppT x y => AppT (subT s x) (subT s y)
  end.

Definition shift {G a} : Sub G (a :: G) := fun _ j => VarT (VS j).
Definition lift {G D a} (s : Sub G D) : Sub (a :: G) (a :: D) :=
  casesV (fun b _ => Tm (a :: D) b) (VarT VZ)
         (fun b i => subT shift (s b i)).
Definition single {G a} (x : Tm G a) : Sub (a :: G) G :=
  casesV (fun b _ => Tm G b) x (fun _ i => VarT i).

Fixpoint sub {G D} (s : Sub G D) (p : Fm G) : Fm D :=
  match p with
  | TopF => TopF
  | BotF => BotF
  | EqF x y => EqF (subT s x) (subT s y)
  | AndF p q => AndF (sub s p) (sub s q)
  | OrF p q => OrF (sub s p) (sub s q)
  | ImpF p q => ImpF (sub s p) (sub s q)
  | IffF p q => IffF (sub s p) (sub s q)
  | AllF p => AllF (sub (lift s) p)
  | ExF p => ExF (sub (lift s) p)
  end.

Definition wkH {G} (a : Ty) (H : list (Fm G)) : list (Fm (a :: G)) :=
  map (sub shift) H.

Inductive Member {G} (p : Fm G) : list (Fm G) -> Type :=
| Here {H} : Member p (p :: H)
| There {q H} : Member p H -> Member p (q :: H).
Arguments Here {G p H}.
Arguments There {G p q H}.

Inductive Deriv : forall {G : Ctx}, list (Fm G) -> Fm G -> Type :=
| DHyp {G} {H : list (Fm G)} {p} : Member p H -> Deriv H p
| DTruth {G} {H : list (Fm G)} : Deriv H TopF
| DAbsurd {G} {H : list (Fm G)} {p} : Deriv H BotF -> Deriv H p
| DIntro {G} {H : list (Fm G)} {p q} : Deriv (p :: H) q -> Deriv H (ImpF p q)
| DMp {G} {H : list (Fm G)} {p q} : Deriv H (ImpF p q) -> Deriv H p -> Deriv H q
| DBoth {G} {H : list (Fm G)} {p q} : Deriv H p -> Deriv H q -> Deriv H (AndF p q)
| DFirst {G} {H : list (Fm G)} {p q} : Deriv H (AndF p q) -> Deriv H p
| DSecond {G} {H : list (Fm G)} {p q} : Deriv H (AndF p q) -> Deriv H q
| DLeft {G} {H : list (Fm G)} {p q} : Deriv H p -> Deriv H (OrF p q)
| DRight {G} {H : list (Fm G)} {p q} : Deriv H q -> Deriv H (OrF p q)
| DCases {G} {H : list (Fm G)} {p q r} :
    Deriv H (OrF p q) -> Deriv (p :: H) r -> Deriv (q :: H) r -> Deriv H r
| DGen {G} {H : list (Fm G)} {a} {p : Fm (a :: G)} : Deriv (wkH a H) p -> Deriv H (AllF p)
| DInst {G} {H : list (Fm G)} {a} (p : Fm (a :: G)) (x : Tm G a) :
    Deriv H (AllF p) -> Deriv H (sub (single x) p)
| DWitness {G} {H : list (Fm G)} {a} {p : Fm (a :: G)} (x : Tm G a) :
    Deriv H (sub (single x) p) -> Deriv H (ExF p)
| DUnpack {G} {H : list (Fm G)} {a} {p : Fm (a :: G)} {q} : Deriv H (ExF p) ->
    Deriv (p :: wkH a H) (sub shift q) -> Deriv H q
| DSame {G} {H : list (Fm G)} {a} {x : Tm G a} : Deriv H (EqF x x)
| DTransport {G} {H : list (Fm G)} {a} {x y : Tm G a} (p : Fm (a :: G)) :
    Deriv H (EqF x y) -> Deriv H (sub (single x) p) -> Deriv H (sub (single y) p)
| DProjL {G} {H : list (Fm G)} {a b} {x : Tm G a} {y : Tm G b} :
    Deriv H (EqF (FstT (PairT x y)) x)
| DProjR {G} {H : list (Fm G)} {a b} {x : Tm G a} {y : Tm G b} :
    Deriv H (EqF (SndT (PairT x y)) y)
| DEta {G} {H : list (Fm G)} {a b} {x : Tm G (TProd a b)} :
    Deriv H (EqF (PairT (FstT x) (SndT x)) x)
| DUnit {G} {H : list (Fm G)} {x y : Tm G TOne} : Deriv H (EqF x y)
| DEquiv {G} {H : list (Fm G)} {p q} :
    Deriv H (ImpF p q) -> Deriv H (ImpF q p) -> Deriv H (IffF p q).
