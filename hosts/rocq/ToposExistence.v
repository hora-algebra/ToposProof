Require Export ToposLogic.
Set Universe Polymorphism.

Section Existence.
Context {E : Base} {T : Topos E}.

(* The least truth value above all instances. *)
Definition some {X A : Ob E} (p : Pred (product X A)) : Pred X :=
  every (imply (every (imply (liftMap pi1 A >>> p) (pi1 >>> pi2))) pi2).

Lemma liftComp {X Y Z : Ob E} (s : Hom Y X) (t : Hom Z Y) (A : Ob E) :
    liftMap t A >>> liftMap s A = liftMap (t >>> s) A.
Proof. unfold liftMap at 1. rewrite pairLift, assoc. reflexivity. Qed.

Lemma somePull {X Y A : Ob E} (s : Hom Y X) (p : Pred (product X A)) :
    s >>> some p = some (liftMap s A >>> p).
Proof.
  unfold some. rewrite everyPull, implyPull, everyPull, implyPull.
  rewrite <- !assoc, !liftComp. unfold liftMap.
  rewrite !pairPull, <- !assoc, !pair1, !pair2, !assoc, !pair1. reflexivity.
Qed.

Lemma someIntro {X A : Ob E} {p : Pred (product X A)} (a : Hom X A)
    (hp : Holds (pair ident a >>> p)) : Holds (some p).
Proof.
  unfold some. apply holdEvery, holdImply. intros Y s k.
  rewrite everyAt in k. specialize (k Y ident (s >>> pi1 >>> a)).
  rewrite idl, implyPull, <- !assoc, pairLift, pair1 in k.
  eapply mp. exact k.
  pose proof (pull hp (s >>> pi1)) as r.
  rewrite <- assoc, pairPull, idr in r. exact r.
Qed.

Lemma someElim {X A : Ob E} {p : Pred (product X A)} {q : Pred X}
    (e : Holds (some p)) (step : Holds (imply p (pi1 >>> q))) : Holds q.
Proof.
  unfold some in e. pose proof (everyElim e q) as k.
  rewrite implyPull, everyPull, implyPull, <- !assoc, liftComp, !pair1 in k.
  unfold liftMap in k.
  rewrite !pair1, !pair2, idr, projections, idl, assoc, pair2 in k.
  eapply mp. exact k. apply (proj2 (holdEvery _)). exact step.
Qed.

Definition Locally {X A : Ob E} (p : Pred (product X A)) :=
  exists Y (e : Hom Y X) (a : Hom Y A), Epi e /\ Holds (pair e a >>> p).

Lemma projectionEpi {X A : Ob E} {p : Pred (product X A)}
    (e : Holds (some p)) : Epi (subobject p >>> pi1).
Proof.
  intros Z f g same. apply holdEqual. eapply someElim. exact e.
  apply holdImply. intros Y s hs. apply subSpec in hs. destruct hs as [t <-].
  rewrite <- (assoc _ pi1 (equal f g)), equalAt.
  rewrite (assoc t (subobject p) pi1), !assoc.
  rewrite !assoc in same. rewrite same. reflexivity.
Qed.

Theorem holdSome {X A : Ob E} (p : Pred (product X A)) :
    Holds (some p) <-> Locally p.
Proof.
  split.
  - intro e. exists (support p), (subobject p >>> pi1), (subobject p >>> pi2).
    split. now apply projectionEpi. rewrite pairEta. apply subSpec. exists ident. apply idl.
  - intros [Y [s [a [epi w]]]]. unfold Holds. apply (epi (Omega E)).
    rewrite truePull, somePull. apply (someIntro a).
    rewrite <- assoc, pairLift, idl. exact w.
Qed.
End Existence.

Print Assumptions holdSome.
