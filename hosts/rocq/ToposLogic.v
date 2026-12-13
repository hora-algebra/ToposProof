Require Export ToposArrows.
Set Universe Polymorphism.

Section Logic.
Context {E : Base} {T : Topos E}.

Definition meet {X : Ob E} (p q : Pred X) :=
  equal (pair p q) (pair trueAt trueAt).

Lemma holdMeet {X : Ob E} (p q : Pred X) : Holds (meet p q) <-> Holds p /\ Holds q.
Proof.
  unfold meet. rewrite holdEqual. unfold Holds. split.
  - intro e. split.
    + pose proof (f_equal (fun z => z >>> pi1) e) as a. cbn in a. now rewrite !pair1 in a.
    + pose proof (f_equal (fun z => z >>> pi2) e) as b. cbn in b. now rewrite !pair2 in b.
  - intros [-> ->]. reflexivity.
Qed.

Lemma meetPull {X Y : Ob E} (s : Hom Y X) (p q : Pred X) :
    s >>> meet p q = meet (s >>> p) (s >>> q).
Proof. unfold meet. rewrite equalPull, !pairPull, truePull. reflexivity. Qed.

Definition imply {X : Ob E} (p q : Pred X) := equal (meet p q) p.

Lemma implyPull {X Y : Ob E} (s : Hom Y X) (p q : Pred X) :
    s >>> imply p q = imply (s >>> p) (s >>> q).
Proof. unfold imply. rewrite equalPull, meetPull. reflexivity. Qed.

Lemma holdImply {X : Ob E} (p q : Pred X) : Holds (imply p q) <->
    forall Y (s : Hom Y X), Holds (s >>> p) -> Holds (s >>> q).
Proof.
  unfold imply. rewrite holdEqual. split.
  - intros e Y s hp. rewrite <- e in hp. rewrite meetPull, holdMeet in hp. exact (proj2 hp).
  - intro k. apply predExt. intros Y s. rewrite meetPull, holdMeet.
    split. apply proj1. intro hp. split. exact hp. now apply k.
Qed.

Lemma mp {X : Ob E} {p q : Pred X} (f : Holds (imply p q)) (hp : Holds p) : Holds q.
Proof.
  pose proof (proj1 (holdImply p q) f X ident) as a. rewrite !idl in a. exact (a hp).
Qed.

Definition every {X A : Ob E} (p : Pred (product X A)) : Pred X :=
  equal (curry p) (curry trueAt).

Lemma everyPull {X Y A : Ob E} (s : Hom Y X) (p : Pred (product X A)) :
    s >>> every p = every (liftMap s A >>> p).
Proof. unfold every. rewrite equalPull, !curryPull, truePull. reflexivity. Qed.

Lemma holdEvery {X A : Ob E} (p : Pred (product X A)) : Holds (every p) <-> Holds p.
Proof.
  unfold every. rewrite holdEqual. unfold Holds. split.
  - intro e. transitivity (pair (pi1 >>> curry p) pi2 >>> ev).
    + symmetry. apply curryBeta.
    + rewrite e. apply curryBeta.
  - intro e. rewrite e. reflexivity.
Qed.

Lemma everyAt {X Y A : Ob E} (p : Pred (product X A)) (s : Hom Y X) :
    Holds (s >>> every p) <->
    forall Z (t : Hom Z Y) (a : Hom Z A), Holds (pair (t >>> s) a >>> p).
Proof.
  rewrite everyPull, holdEvery. split.
  - intros e Z t a. pose proof (pull e (pair t a)) as r.
    now rewrite <- assoc, pairLift in r.
  - intro f. exact (f _ pi1 pi2).
Qed.

Lemma everyElim {X A : Ob E} {p : Pred (product X A)}
    (e : Holds (every p)) (a : Hom X A) : Holds (pair ident a >>> p).
Proof. apply pull, holdEvery. exact e. Qed.

Definition bottom (X : Ob E) : Pred X := every (pi2 (X := X) (Y := Omega E)).

Lemma bottomPull {X Y : Ob E} (s : Hom Y X) : s >>> bottom X = bottom Y.
Proof. unfold bottom. rewrite everyPull. unfold liftMap. now rewrite pair2. Qed.

Lemma absurd {X : Ob E} (e : Holds (bottom X)) (p : Pred X) : Holds p.
Proof. pose proof (everyElim e p) as k. now rewrite pair2 in k. Qed.
End Logic.

Section Disjunction.
Context {E : Base} {T : Topos E}.

Definition join {X : Ob E} (p q : Pred X) : Pred X :=
  every (imply (imply (pi1 >>> p) pi2) (imply (imply (pi1 >>> q) pi2) pi2)).

Lemma joinPull {X Y : Ob E} (s : Hom Y X) (p q : Pred X) :
    s >>> join p q = join (s >>> p) (s >>> q).
Proof.
  unfold join. rewrite everyPull, !implyPull. unfold liftMap.
  rewrite <- !assoc, !pair1, !pair2. reflexivity.
Qed.

Lemma joinLeft {X : Ob E} {p : Pred X} (hp : Holds p) (q : Pred X) : Holds (join p q).
Proof.
  unfold join. apply holdEvery, holdImply. intros Y s hs.
  rewrite implyPull in hs |- *.
  assert (e : Holds (s >>> pi2)) by (eapply mp; [exact hs | apply pull, pull, hp]).
  apply holdImply. intros Z t _. apply pull, e.
Qed.

Lemma joinRight {X : Ob E} (p : Pred X) {q : Pred X} (hq : Holds q) : Holds (join p q).
Proof.
  unfold join. apply holdEvery, holdImply. intros Y s _.
  rewrite implyPull. apply holdImply. intros Z t ht.
  rewrite !implyPull in ht. eapply mp. exact ht. apply pull, pull, pull, hq.
Qed.

Lemma joinElim {X : Ob E} {p q r : Pred X} (e : Holds (join p q))
    (f : Holds (imply p r)) (g : Holds (imply q r)) : Holds r.
Proof.
  unfold join in e. pose proof (everyElim e r) as k.
  rewrite !implyPull, <- !assoc, !pair1, !pair2, !idl in k.
  exact (mp (mp k f) g).
Qed.
End Disjunction.
