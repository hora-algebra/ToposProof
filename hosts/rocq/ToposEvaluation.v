Require Export ToposSyntax ToposExistence.
Set Universe Polymorphism.

Section Evaluation.
Context {E : Base} {T : Topos E} (atoms : nat -> Ob E).

Fixpoint El (a : Ty) : Ob E :=
  match a with
  | TAtom n => atoms n
  | TOne => One E
  | TProp => Omega E
  | TProd a b => product (El a) (El b)
  | TArr a b => exponential (El a) (El b)
  end.

Definition Env (G : Ctx) (X : Ob E) := forall a, Var G a -> Hom X (El a).

Definition along {G X Y} (r : Env G X) (s : Hom Y X) : Env G Y :=
  fun b i => s >>> r b i.

Definition extend {G X a} (r : Env G X) (x : Hom X (El a)) : Env (a :: G) X :=
  casesV (fun b _ => Hom X (El b)) x r.

Definition up {G X} (r : Env G X) (a : Ty) : Env (a :: G) (product X (El a)) :=
  extend (along r pi1) pi2.

Fixpoint contextObj (G : Ctx) : Ob E :=
  match G with
  | nil => One E
  | a :: D => product (contextObj D) (El a)
  end.

Definition emptyEnv {X} : Env nil X :=
  fun a (j : Var nil a) => match j with end.

Fixpoint taut (G : Ctx) : Env G (contextObj G) :=
  match G with
  | nil => emptyEnv
  | a :: D => up (taut D) a
  end.

Fixpoint val {G a X} (t : Tm G a) (r : Env G X) : Hom X (El a) :=
  match t with
  | VarT i => r _ i
  | UnitT => bang
  | TopF => trueAt
  | BotF => bottom X
  | FstT x => val x r >>> pi1
  | SndT x => val x r >>> pi2
  | PairT x y => pair (val x r) (val y r)
  | AppT f x => app (val f r) (val x r)
  | EqF x y => equal (val x r) (val y r)
  | AndF p q => meet (val p r) (val q r)
  | OrF p q => join (val p r) (val q r)
  | ImpF p q => imply (val p r) (val q r)
  | @LamT _ a _ t => curry (val t (up r a))
  | @AllF _ a p => every (val p (up r a))
  | @ExF _ a p => some (val p (up r a))
  end.

Definition denote {G a} (t : Tm G a) := val t (taut G).

Definition Pull {G D X Y} (w : Ren G D) (s : Hom Y X) (r : Env G X) (d : Env D Y) :=
  forall a (i : Var G a), s >>> r a i = d a (w a i).

Lemma pullLift {G D X Y} {w : Ren G D} {s : Hom Y X} {r : Env G X} {d : Env D Y}
    (e : Pull w s r d) (a : Ty) :
    Pull (liftRen w) (liftMap s (El a)) (up r a) (up d a).
Proof.
  unfold Pull. apply casesV.
  - apply pair2.
  - intros b i. change (liftMap s (El a) >>> pi1 >>> r b i = pi1 >>> d b (w b i)).
    unfold liftMap. rewrite <- assoc, pair1, assoc, e. reflexivity.
Qed.

Lemma renValue {G D a X Y} {w : Ren G D} {s : Hom Y X} {r : Env G X} {d : Env D Y}
    (e : Pull w s r d) (t : Tm G a) :
    s >>> val t r = val (ren w t) d.
Proof.
  revert D X Y w s r d e. induction t; intros D X Y w s r d e; cbn [val ren El].
  - apply e.
  - apply terminal.
  - apply truePull.
  - apply bottomPull.
  - rewrite <- assoc. f_equal. apply IHt, e.
  - rewrite <- assoc. f_equal. apply IHt, e.
  - rewrite pairPull. f_equal. apply IHt1, e. apply IHt2, e.
  - rewrite appPull. f_equal. apply IHt1, e. apply IHt2, e.
  - rewrite equalPull. f_equal. apply IHt1, e. apply IHt2, e.
  - rewrite meetPull. f_equal. apply IHt1, e. apply IHt2, e.
  - rewrite joinPull. f_equal. apply IHt1, e. apply IHt2, e.
  - rewrite implyPull. f_equal. apply IHt1, e. apply IHt2, e.
  - rewrite curryPull. f_equal. apply IHt, pullLift, e.
  - rewrite everyPull. f_equal. apply IHt, pullLift, e.
  - rewrite somePull. f_equal. apply IHt, pullLift, e.
Qed.

Definition IdRen {G} (w : Ren G G) := forall a (i : Var G a), w a i = i.

Lemma liftIdRen {G a} {w : Ren G G} (e : IdRen w) : IdRen (liftRen (a := a) w).
Proof.
  unfold IdRen. apply casesV. reflexivity.
  intros b i. change (VS (b := a) (w b i) = VS i). now rewrite e.
Qed.

Lemma renId {G a} (t : Tm G a) : forall r : Ren G G, IdRen r -> ren r t = t.
Proof.
  induction t; intros r e; cbn [ren]; f_equal; auto using liftIdRen.
Qed.

Lemma reindex {G a X Y} (t : Tm G a) (r : Env G X) (s : Hom Y X) :
    s >>> val t r = val t (along r s).
Proof.
  pose (w := (fun a (i : Var G a) => i)).
  assert (e : Pull w s r (along r s)) by (intros a0 i; reflexivity).
  rewrite (renValue e t), renId. reflexivity. intros b i. reflexivity.
Qed.

Lemma valueWk {G X a b} (t : Tm G a) (r : Env G X) (x : Hom X (El b)) :
    val (wk t) (extend r x) = val t r.
Proof.
  assert (e : Pull shift ident r (extend r x)) by (intros c i; apply idl).
  unfold wk. rewrite <- (renValue e), idl. reflexivity.
Qed.

Lemma pairValue {G X Y a b} (t : Tm (a :: G) b) (r : Env G X)
    (s : Hom Y X) (x : Hom Y (El a)) :
    pair s x >>> val t (up r a) = val t (extend (along r s) x).
Proof.
  pose (w := (fun c (i : Var (a :: G) c) => i)).
  assert (e : Pull w (pair s x) (up r a) (extend (along r s) x)).
  { unfold Pull. apply casesV. apply pair2.
    intros c i. change (pair s x >>> pi1 >>> r c i = s >>> r c i).
    rewrite <- assoc, pair1. reflexivity. }
  rewrite (renValue e t), renId. reflexivity. intros c i. reflexivity.
Qed.

Lemma atElement {G X a b} (t : Tm (a :: G) b) (r : Env G X) (x : Hom X (El a)) :
    pair ident x >>> val t (up r a) = val t (extend r x).
Proof.
  pose (w := (fun c (i : Var (a :: G) c) => i)).
  assert (e : Pull w (pair ident x) (up r a) (extend r x)).
  { unfold Pull. apply casesV. apply pair2.
    intros c i. change (pair ident x >>> pi1 >>> r c i = r c i).
    rewrite <- assoc, pair1, idl. reflexivity. }
  rewrite (renValue e t), renId. reflexivity. intros c i. reflexivity.
Qed.

Definition Agrees {G D X} (w : Sub G D) (d : Env D X) (r : Env G X) :=
  forall a (i : Var G a), val (w a i) d = r a i.

Lemma lifted {G D X} {w : Sub G D} {d : Env D X} {r : Env G X}
    (e : Agrees w d r) (a : Ty) :
    Agrees (liftSub w) (up d a) (up r a).
Proof.
  unfold Agrees. apply casesV. reflexivity.
  intros b i. change (val (wk (w b i)) (extend (along d pi1) (pi2 (Y := El a))) = pi1 >>> r b i).
  rewrite valueWk, <- reindex, e. reflexivity.
Qed.

Lemma substitution {G D X a} {w : Sub G D} {d : Env D X} {r : Env G X}
    (e : Agrees w d r) (t : Tm G a) :
    val (sub w t) d = val t r.
Proof.
  revert D X w d r e. induction t; intros D X w d r e; cbn [val sub]; try reflexivity.
  - apply e.
  - f_equal. apply IHt, e.
  - f_equal. apply IHt, e.
  - f_equal. apply IHt1, e. apply IHt2, e.
  - f_equal. apply IHt1, e. apply IHt2, e.
  - f_equal. apply IHt1, e. apply IHt2, e.
  - f_equal. apply IHt1, e. apply IHt2, e.
  - f_equal. apply IHt1, e. apply IHt2, e.
  - f_equal. apply IHt1, e. apply IHt2, e.
  - f_equal. apply IHt, lifted, e.
  - f_equal. apply IHt, lifted, e.
  - f_equal. apply IHt, lifted, e.
Qed.

Lemma instantiate {G X a b} (t : Tm (a :: G) b) (x : Tm G a) (r : Env G X) :
    val (sub (single x) t) r = val t (extend r (val x r)).
Proof.
  apply substitution. unfold Agrees. apply casesV. reflexivity. intros c i. reflexivity.
Qed.

Lemma betaValue {G X a b} (t : Tm (a :: G) b) (x : Tm G a) (r : Env G X) :
    val (AppT (LamT t) x) r = val (sub (single x) t) r.
Proof.
  cbn [val]. rewrite <- (idl (curry _)), applyCurry, atElement, instantiate. reflexivity.
Qed.

Lemma atVarValue {G X a b} (f : Tm G (TArr a b)) (r : Env G X) :
    val (atVar f) (up r a) = app (pi1 >>> val f r) pi2.
Proof.
  unfold atVar, up. cbn [val]. f_equal.
  rewrite valueWk, <- reindex. reflexivity.
Qed.
End Evaluation.

Print Assumptions substitution.
Print Assumptions reindex.
