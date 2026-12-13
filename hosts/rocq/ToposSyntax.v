(* All types and terms of the internal language. *)
From Corelib Require Export Lists.ListDef.
Open Scope list_scope.

Inductive Ty : Type :=
| TAtom : nat -> Ty
| TOne : Ty
| TProp : Ty
| TProd : Ty -> Ty -> Ty
| TArr : Ty -> Ty -> Ty.
Definition Ctx := list Ty.

Inductive Var : Ctx -> Ty -> Type :=
| VZ {G a} : Var (a :: G) a
| VS {G a b} : Var G a -> Var (b :: G) a.

(* Dependent case distinction at a nonempty context, by ordinary elimination. *)
Polymorphic Definition casesV {G a} (P : forall b, Var (a :: G) b -> Type)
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
| TopF : Tm G TProp
| BotF : Tm G TProp
| FstT {a b} : Tm G (TProd a b) -> Tm G a
| SndT {a b} : Tm G (TProd a b) -> Tm G b
| PairT {a b} : Tm G a -> Tm G b -> Tm G (TProd a b)
| AppT {a b} : Tm G (TArr a b) -> Tm G a -> Tm G b
| EqF {a} : Tm G a -> Tm G a -> Tm G TProp
| AndF : Tm G TProp -> Tm G TProp -> Tm G TProp
| OrF : Tm G TProp -> Tm G TProp -> Tm G TProp
| ImpF : Tm G TProp -> Tm G TProp -> Tm G TProp
| LamT {a b} : Tm (a :: G) b -> Tm G (TArr a b)
| AllF {a} : Tm (a :: G) TProp -> Tm G TProp
| ExF {a} : Tm (a :: G) TProp -> Tm G TProp.
Arguments VarT {G a}.
Arguments UnitT {G}.
Arguments TopF {G}.
Arguments BotF {G}.
Arguments FstT {G a b}.
Arguments SndT {G a b}.
Arguments PairT {G a b}.
Arguments AppT {G a b}.
Arguments EqF {G a}.
Arguments AndF {G}.
Arguments OrF {G}.
Arguments ImpF {G}.
Arguments LamT {G a b}.
Arguments AllF {G a}.
Arguments ExF {G a}.

Definition Fm (G : Ctx) := Tm G TProp.

Definition Ren (G D : Ctx) := forall a, Var G a -> Var D a.
Definition liftRen {G D a} (r : Ren G D) : Ren (a :: G) (a :: D) :=
  casesV (fun b _ => Var (a :: D) b) VZ (fun b i => VS (r b i)).

Fixpoint ren {G D a} (r : Ren G D) (t : Tm G a) : Tm D a :=
  match t with
  | VarT i => VarT (r _ i)
  | UnitT => UnitT
  | TopF => TopF
  | BotF => BotF
  | FstT x => FstT (ren r x)
  | SndT x => SndT (ren r x)
  | PairT x y => PairT (ren r x) (ren r y)
  | AppT f x => AppT (ren r f) (ren r x)
  | EqF x y => EqF (ren r x) (ren r y)
  | AndF x y => AndF (ren r x) (ren r y)
  | OrF x y => OrF (ren r x) (ren r y)
  | ImpF x y => ImpF (ren r x) (ren r y)
  | LamT x => LamT (ren (liftRen r) x)
  | AllF x => AllF (ren (liftRen r) x)
  | ExF x => ExF (ren (liftRen r) x)
  end.

Definition shift {G a} : Ren G (a :: G) := fun _ i => VS i.
Definition wk {G a b} (t : Tm G a) : Tm (b :: G) a := ren shift t.

Definition Sub (G D : Ctx) := forall a, Var G a -> Tm D a.
Definition liftSub {G D a} (s : Sub G D) : Sub (a :: G) (a :: D) :=
  casesV (fun b _ => Tm (a :: D) b) (VarT VZ) (fun b i => wk (s b i)).
Definition single {G a} (x : Tm G a) : Sub (a :: G) G :=
  casesV (fun b _ => Tm G b) x (fun _ i => VarT i).

Fixpoint sub {G D a} (r : Sub G D) (t : Tm G a) : Tm D a :=
  match t with
  | VarT i => r _ i
  | UnitT => UnitT
  | TopF => TopF
  | BotF => BotF
  | FstT x => FstT (sub r x)
  | SndT x => SndT (sub r x)
  | PairT x y => PairT (sub r x) (sub r y)
  | AppT f x => AppT (sub r f) (sub r x)
  | EqF x y => EqF (sub r x) (sub r y)
  | AndF x y => AndF (sub r x) (sub r y)
  | OrF x y => OrF (sub r x) (sub r y)
  | ImpF x y => ImpF (sub r x) (sub r y)
  | LamT x => LamT (sub (liftSub r) x)
  | AllF x => AllF (sub (liftSub r) x)
  | ExF x => ExF (sub (liftSub r) x)
  end.

Definition wkH {G} (a : Ty) (H : list (Fm G)) : list (Fm (a :: G)) :=
  map wk H.

Definition atVar {G a b} (f : Tm G (TArr a b)) : Tm (a :: G) b := AppT (wk f) (VarT VZ).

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
    Deriv (p :: wkH a H) (wk q) -> Deriv H q
| DSame {G} {H : list (Fm G)} {a} {x : Tm G a} : Deriv H (EqF x x)
| DTransport {G} {H : list (Fm G)} {a} {x y : Tm G a} (p : Fm (a :: G)) :
    Deriv H (EqF x y) -> Deriv H (sub (single x) p) -> Deriv H (sub (single y) p)
| DBeta {G} {H : list (Fm G)} {a b} {t : Tm (a :: G) b} {x : Tm G a} :
    Deriv H (EqF (AppT (LamT t) x) (sub (single x) t))
| DProjL {G} {H : list (Fm G)} {a b} {x : Tm G a} {y : Tm G b} :
    Deriv H (EqF (FstT (PairT x y)) x)
| DProjR {G} {H : list (Fm G)} {a b} {x : Tm G a} {y : Tm G b} :
    Deriv H (EqF (SndT (PairT x y)) y)
| DEta {G} {H : list (Fm G)} {a b} {x : Tm G (TProd a b)} :
    Deriv H (EqF (PairT (FstT x) (SndT x)) x)
| DUnit {G} {H : list (Fm G)} {x y : Tm G TOne} : Deriv H (EqF x y)
| DExt {G} {H : list (Fm G)} {a b} {f g : Tm G (TArr a b)} :
    Deriv (wkH a H) (EqF (atVar f) (atVar g)) -> Deriv H (EqF f g)
| DEquiv {G} {H : list (Fm G)} {p q} :
    Deriv H (ImpF p q) -> Deriv H (ImpF q p) -> Deriv H (EqF p q).
