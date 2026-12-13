Require Export Calculus.

Section Models.
Variable I : nat -> Type.

Fixpoint El (a : Ty) : Type :=
  match a with
  | TAtom n => I n
  | TOne => unit
  | TProd a b => prod (El a) (El b)
  | TArr a b => El a -> El b
  end.

Definition Env (G : Ctx) := forall a, Var G a -> El a.
Definition extend {G a} (r : Env G) (x : El a) : Env (a :: G) :=
  casesV (fun b _ => El b) x r.

Fixpoint val {G a} (t : Tm G a) (r : Env G) : El a :=
  match t with
  | VarT i => r _ i
  | UnitT => tt
  | PairT x y => (val x r, val y r)
  | FstT x => fst (val x r)
  | SndT x => snd (val x r)
  | AppT x y => val x r (val y r)
  end.

Fixpoint TrueAt {G} (p : Fm G) (r : Env G) : Prop :=
  match p with
  | TopF => True
  | BotF => False
  | EqF x y => val x r = val y r
  | AndF p q => TrueAt p r /\ TrueAt q r
  | OrF p q => TrueAt p r \/ TrueAt q r
  | ImpF p q => TrueAt p r -> TrueAt q r
  | IffF p q => TrueAt p r <-> TrueAt q r
  | @AllF _ a p => forall x : El a, TrueAt p (extend r x)
  | @ExF _ a p => exists x : El a, TrueAt p (extend r x)
  end.

Definition Agrees {G D} (s : Sub G D) (d : Env D) (r : Env G) :=
  forall a (j : Var G a), val (s a j) d = r a j.

Lemma evalSub {G D a} (s : Sub G D) d r (h : Agrees s d r) (t : Tm G a) :
  val (subT s t) d = val t r.
Proof.
  induction t; simpl; try rewrite IHt; try rewrite IHt1, IHt2; try reflexivity.
  apply h.
Qed.

Lemma shifted {G a} (r : Env G) (x : El a) : Agrees shift (extend r x) r.
Proof. intros b i; reflexivity. Qed.

Lemma lifted {G D a} (s : Sub G D) d r (h : Agrees s d r) (x : El a) :
  Agrees (lift s) (extend d x) (extend r x).
Proof.
  unfold Agrees. apply casesV.
  - reflexivity.
  - intros b i. change (val (subT shift (s b i)) (extend d x) = r b i).
    rewrite (evalSub _ _ _ (shifted d x)). apply h.
Qed.

Lemma substFormula {G D} (p : Fm G) (s : Sub G D) d r (h : Agrees s d r) :
  TrueAt (sub s p) d <-> TrueAt p r.
Proof.
  revert D s d r h. induction p; intros D s d r h; simpl.
  - split; trivial.
  - split; trivial.
  - rewrite (evalSub _ _ _ h), (evalSub _ _ _ h). split; trivial.
  - destruct (IHp1 D s d r h), (IHp2 D s d r h). split; intros [a b]; auto.
  - destruct (IHp1 D s d r h), (IHp2 D s d r h). split; intros [a|b]; auto.
  - destruct (IHp1 D s d r h), (IHp2 D s d r h). split; auto.
  - destruct (IHp1 D s d r h), (IHp2 D s d r h). split; intros [a b]; split; auto.
  - split; intros k x; apply (IHp _ _ _ _ (lifted _ _ _ h x)); apply k.
  - split; intros [x hx]; exists x; apply (IHp _ _ _ _ (lifted _ _ _ h x)); exact hx.
Qed.

Lemma instanceAt {G a} (p : Fm (a :: G)) (x : Tm G a) (r : Env G) :
  TrueAt (sub (single x) p) r <-> TrueAt p (extend r (val x r)).
Proof.
  apply substFormula. unfold Agrees. apply casesV; intros; reflexivity.
Qed.

Fixpoint Satisfies {G} (H : list (Fm G)) (r : Env G) : Prop :=
  match H with
  | nil => True
  | p :: l => TrueAt p r /\ Satisfies l r
  end.

Lemma lookup {G} {p : Fm G} {H} (m : Member p H) (r : Env G) :
  Satisfies H r -> TrueAt p r.
Proof. induction m; simpl; intros [a b]; auto. Qed.

Lemma weaken {G a} (H : list (Fm G)) (r : Env G) (x : El a) :
  Satisfies H r -> Satisfies (wkH a H) (extend r x).
Proof.
  induction H as [|p H ih]; simpl; auto.
  intros [hp h]. split.
  - apply (substFormula p _ _ _ (shifted r x)); exact hp.
  - apply ih; exact h.
Qed.

Theorem sound {G} {H : list (Fm G)} {p} (d : Deriv H p) :
  forall r, Satisfies H r -> TrueAt p r.
Proof.
  induction d; intros r0 h; simpl in *.
  - eapply lookup; eassumption.
  - constructor.
  - destruct (IHd r0 h).
  - intro x. apply IHd. simpl. auto.
  - apply (IHd1 r0 h). apply IHd2; exact h.
  - split; auto.
  - exact (proj1 (IHd r0 h)).
  - exact (proj2 (IHd r0 h)).
  - left; auto.
  - right; auto.
  - destruct (IHd1 r0 h) as [hp|hq].
    + apply IHd2; auto.
    + apply IHd3; auto.
  - intro x. apply IHd. apply weaken; exact h.
  - apply instanceAt. apply (IHd r0 h).
  - exists (val x r0). apply instanceAt. apply IHd; exact h.
  - destruct (IHd1 r0 h) as [x hx].
    apply (substFormula q _ _ _ (shifted r0 x)).
    apply IHd2. split; [exact hx | apply weaken; exact h].
  - reflexivity.
  - apply instanceAt. rewrite <- (IHd1 r0 h). apply instanceAt. apply IHd2; exact h.
  - reflexivity.
  - reflexivity.
  - destruct (val x r0); reflexivity.
  - destruct (val x r0), (val y r0); reflexivity.
  - split; auto.
Qed.
End Models.
Print Assumptions sound.
