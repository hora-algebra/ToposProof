From Corelib Require Export Setoids.Setoid.
Require Export ToposCategory.
Set Universe Polymorphism.

Section Arrows.
Context {E : Base}.

Lemma prodExt {X A B : Ob E} {s t : Hom X (product A B)} :
    s >>> pi1 = t >>> pi1 -> s >>> pi2 = t >>> pi2 -> s = t.
Proof.
  intros e f. transitivity (pair (s >>> pi1) (s >>> pi2)).
  - symmetry. apply pairEta.
  - rewrite e, f. apply pairEta.
Qed.

Lemma pairPull {X Y A B : Ob E} (s : Hom Y X) (x : Hom X A) (y : Hom X B) :
    s >>> pair x y = pair (s >>> x) (s >>> y).
Proof.
  apply prodExt.
  - rewrite assoc, !pair1. reflexivity.
  - rewrite assoc, !pair2. reflexivity.
Qed.

Lemma projections {X Y : Ob E} : pair (pi1 (X := X) (Y := Y)) pi2 = ident.
Proof. apply prodExt. rewrite pair1, idl. reflexivity. rewrite pair2, idl. reflexivity. Qed.

Lemma truePull {X Y : Ob E} (s : Hom Y X) : s >>> trueAt = trueAt.
Proof. unfold trueAt. rewrite <- assoc, (terminal (s >>> bang)). reflexivity. Qed.

Lemma pull {X Y : Ob E} {p : Pred X} (e : Holds p) (s : Hom Y X) : Holds (s >>> p).
Proof. unfold Holds in *. rewrite e. apply truePull. Qed.

Definition liftMap {X Y : Ob E} (s : Hom Y X) (A : Ob E) : Hom (product Y A) (product X A) :=
  pair (pi1 >>> s) pi2.

Lemma pairLift {X Y Z A : Ob E} (s : Hom Y X) (u : Hom Z Y) (a : Hom Z A) :
    pair u a >>> liftMap s A = pair (u >>> s) a.
Proof. unfold liftMap. rewrite pairPull, <- assoc, pair1, pair2. reflexivity. Qed.

Definition app {X A B : Ob E} (f : Hom X (exponential A B)) (x : Hom X A) : Hom X B := pair f x >>> ev.

Lemma appPull {X Y A B : Ob E} (s : Hom Y X) (f : Hom X (exponential A B)) (x : Hom X A) :
    s >>> app f x = app (s >>> f) (s >>> x).
Proof. unfold app. rewrite <- assoc, pairPull. reflexivity. Qed.

Lemma applyCurry {X Y A B : Ob E} (f : Hom (product X A) B) (s : Hom Y X) (a : Hom Y A) :
    app (s >>> curry f) a = pair s a >>> f.
Proof.
  unfold app.
  pose proof (f_equal (fun k => pair s a >>> k) (curryBeta f)) as e.
  cbn in e. rewrite <- assoc, pairPull, <- assoc, pair1, pair2 in e. exact e.
Qed.

Lemma expExt {X A B : Ob E} {f g : Hom X (exponential A B)}
    (e : forall Y (s : Hom Y X) (a : Hom Y A), app (s >>> f) a = app (s >>> g) a) :
    f = g.
Proof.
  specialize (e _ pi1 pi2). unfold app in e.
  rewrite <- (curryEta f), <- (curryEta g), e. reflexivity.
Qed.

Lemma curryPull {X Y A B : Ob E} (s : Hom Y X) (f : Hom (product X A) B) :
    s >>> curry f = curry (liftMap s A >>> f).
Proof.
  apply expExt. intros U t a. rewrite <- assoc, !applyCurry, <- assoc, pairLift. reflexivity.
Qed.
End Arrows.

Section Classifier.
Context {E : Base} {T : Topos E}.

Definition support {X : Ob E} (p : Pred X) := eqObj p trueAt.
Definition subobject {X : Ob E} (p : Pred X) : Hom (support p) X := inc p trueAt.

Lemma through {X A Y : Ob E} (f g : Hom X A) (s : Hom Y X) :
    s >>> f = s >>> g <-> exists t, t >>> inc f g = s.
Proof.
  split. apply factor.
  intros [t <-]. rewrite !assoc, condition. reflexivity.
Qed.

Lemma subSpec {X : Ob E} (p : Pred X) : Classifies (subobject p) p.
Proof.
  intros Y s. unfold subobject, support. rewrite <- through, truePull. reflexivity.
Qed.

Lemma subMono {X : Ob E} (p : Pred X) : Mono (subobject p).
Proof. intros Y s t. apply incMono. Qed.

Lemma predExt {X : Ob E} {p q : Pred X}
    (e : forall Y (s : Hom Y X), Holds (s >>> p) <-> Holds (s >>> q)) : p = q.
Proof.
  transitivity (classify (subobject p) (subMono p)).
  - apply classifyUnique, subSpec.
  - symmetry. apply classifyUnique. intros Y s.
    rewrite <- e. apply subSpec.
Qed.

Definition equal {X A : Ob E} (f g : Hom X A) : Pred X :=
  classify (inc f g) (fun U => incMono f g (U := U)).

Lemma equalAt {X A Y : Ob E} (f g : Hom X A) (s : Hom Y X) :
    Holds (s >>> equal f g) <-> s >>> f = s >>> g.
Proof. unfold equal. rewrite through. apply spec. Qed.

Lemma holdEqual {X A : Ob E} (f g : Hom X A) :
    Holds (equal f g) <-> f = g.
Proof. pose proof (equalAt f g ident) as e. rewrite !idl in e. exact e. Qed.

Lemma equalPull {X Y A : Ob E} (s : Hom Y X) (f g : Hom X A) :
    s >>> equal f g = equal (s >>> f) (s >>> g).
Proof. apply predExt. intros Z t. rewrite <- assoc, !equalAt, !assoc. reflexivity. Qed.
End Classifier.
