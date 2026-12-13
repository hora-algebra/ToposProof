Require Export ToposEvaluation.
Set Universe Polymorphism.

Section Soundness.
Context {E : Base} {T : Topos E} (atoms : nat -> Ob E).

Fixpoint Sat {G X} (H : list (Fm G)) (r : Env atoms G X) : Prop :=
  match H with
  | nil => True
  | p :: K => Holds (val atoms p r) /\ Sat K r
  end.

Lemma assumed {G X} (r : Env atoms G X) {p H} (i : Member p H) :
    Sat H r -> Holds (val atoms p r).
Proof. induction i; cbn [Sat]; intros [e w]; auto. Qed.

Lemma restrict {G X Y} (H : list (Fm G)) (r : Env atoms G X) (s : Hom Y X) :
    Sat H r -> Sat H (along atoms r s).
Proof.
  induction H as [|p H k]; cbn [Sat]. auto.
  intros [a w]. split. rewrite <- reindex. apply pull, a. now apply k.
Qed.

Lemma weaken {G X a} (H : list (Fm G)) (r : Env atoms G X) (x : Hom X (El atoms a)) :
    Sat H r -> Sat (wkH a H) (extend atoms r x).
Proof.
  induction H as [|p H k]; cbn [wkH map Sat]. auto.
  intros [e w]. split. rewrite valueWk. exact e. apply k, w.
Qed.

Lemma upstairs {G X} (H : list (Fm G)) (r : Env atoms G X) a :
    Sat H r -> Sat (wkH a H) (up atoms r a).
Proof. unfold up. intro w. apply weaken, restrict, w. Qed.

Definition Entails {G} (H : list (Fm G)) (p : Fm G) :=
  forall X (r : Env atoms G X), Sat H r -> Holds (val atoms p r).

Lemma discharge {G} {H : list (Fm G)} {p q} :
    Entails (p :: H) q -> Entails H (ImpF p q).
Proof.
  intros step X r w. cbn [val]. apply holdImply.
  intros Y s a. change (Holds (s >>> val atoms p r)) in a.
  change (Holds (s >>> val atoms q r)). rewrite reindex in a |- *. apply step. split.
  - exact a.
  - apply restrict, w.
Qed.

(* Use the branch on a cover and descend only the original conclusion. *)
Lemma localElim {G} {H : list (Fm G)} {a} {p : Fm (a :: G)} {q} :
    Entails H (ExF p) -> Entails (p :: wkH a H) (wk q) -> Entails H q.
Proof.
  intros existsProof step X r w.
  specialize (existsProof X r w). cbn [val] in existsProof.
  apply holdSome in existsProof. destruct existsProof as [Y [s [x [epi hp]]]].
  apply (epi (Omega E)). rewrite truePull. change (Holds (s >>> val atoms q r)). rewrite reindex.
  rewrite <- (valueWk atoms q (along atoms r s) x).
  apply step. split. rewrite <- (pairValue atoms p r s x). exact hp.
  apply weaken, restrict, w.
Qed.

Theorem sound {G} {H : list (Fm G)} {p} (d : Deriv H p) : Entails H p.
Proof.
  induction d; intros X r0 w; cbn [val].
  - eapply assumed; eassumption.
  - reflexivity.
  - apply absurd. exact (IHd X r0 w).
  - exact (discharge IHd X r0 w).
  - exact (mp (IHd1 X r0 w) (IHd2 X r0 w)).
  - apply holdMeet. split. exact (IHd1 X r0 w). exact (IHd2 X r0 w).
  - exact (proj1 (proj1 (holdMeet _ _) (IHd X r0 w))).
  - exact (proj2 (proj1 (holdMeet _ _) (IHd X r0 w))).
  - apply joinLeft. exact (IHd X r0 w).
  - apply joinRight. exact (IHd X r0 w).
  - exact (joinElim (IHd1 X r0 w) (discharge IHd2 X r0 w) (discharge IHd3 X r0 w)).
  - apply holdEvery. apply IHd. now apply upstairs.
  - rewrite instantiate, <- atElement. apply everyElim. exact (IHd X r0 w).
  - apply (someIntro (val atoms x r0)). pose proof (IHd X r0 w) as k.
    rewrite instantiate, <- atElement in k. exact k.
  - exact (localElim IHd1 IHd2 X r0 w).
  - apply holdEqual. reflexivity.
  - assert (same : val atoms x r0 = val atoms y r0) by (apply holdEqual; exact (IHd1 X r0 w)).
    pose proof (IHd2 X r0 w) as old.
    rewrite instantiate in old |- *. rewrite <- same. exact old.
  - apply holdEqual. apply betaValue.
  - apply holdEqual. apply pair1.
  - apply holdEqual. apply pair2.
  - apply holdEqual. apply pairEta.
  - apply holdEqual. transitivity (@bang E X). apply terminal. symmetry. apply terminal.
  - apply holdEqual. pose proof (IHd _ _ (upstairs H r0 a w)) as k.
    cbn [val] in k. rewrite holdEqual, !atVarValue in k.
    unfold app in k. rewrite <- (curryEta (val atoms f r0)), <- (curryEta (val atoms g r0)).
    exact (f_equal curry k).
  - apply holdEqual. apply predExt. intros Y s. split.
    + exact (proj1 (holdImply _ _) (IHd1 X r0 w) Y s).
    + exact (proj1 (holdImply _ _) (IHd2 X r0 w) Y s).
Qed.

Fixpoint premises {G} (H : list (Fm G)) : Pred (contextObj atoms G) :=
  match H with
  | nil => trueAt
  | q :: K => meet (denote atoms q) (premises K)
  end.

Lemma premisesAt {G X} (H : list (Fm G)) (s : Hom X (contextObj atoms G)) :
    Holds (s >>> premises H) <-> Sat H (along atoms (taut atoms G) s).
Proof.
  induction H as [|p H k]; cbn [premises Sat].
  - split. auto. intros _. apply truePull.
  - rewrite meetPull, holdMeet, k.
    assert (e : @comp E X (contextObj atoms G) (Omega E) s (denote atoms p) = val atoms p (along atoms (taut atoms G) s))
      by exact (reindex atoms p (taut atoms G) s).
    rewrite e. reflexivity.
Qed.

Definition Included {X : Ob E} (p q : Pred X) :=
  exists k : Hom (support p) (support q), k >>> subobject q = subobject p.

Theorem inclusion {G} {H : list (Fm G)} {p} (d : Deriv H p) :
    Included (premises H) (denote atoms p).
Proof.
  unfold Included. apply subSpec.
  change (Holds (subobject (premises H) >>> val atoms p (taut atoms G))).
  rewrite reindex. apply (sound d). apply premisesAt, subSpec.
  exists ident. apply idl.
Qed.

Record TheoryModel {G} (H : list (Fm G)) := {
  operations : Env atoms G (One E);
  laws : Sat H operations
}.

Theorem interpret {G} {H : list (Fm G)} {p} (d : Deriv H p) (M : TheoryModel H) :
    Holds (val atoms p (operations _ M)).
Proof. apply (sound d), laws. Qed.
End Soundness.

Print Assumptions sound.
Print Assumptions inclusion.
Print Assumptions interpret.
