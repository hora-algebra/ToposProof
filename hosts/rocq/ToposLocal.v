Require Export ToposReplay.
Set Universe Polymorphism.

Definition A := TAtom 0.
Definition cover : Fm nil := ExF (a := A) TopF.
Definition diagonal : Fm nil :=
  ExF (a := A) (ExF (a := A) (EqF (VarT (VS VZ)) (VarT VZ))).

Definition input : Bytes :=
  84 :: 80 :: 1 :: 0 :: 1 :: 14 :: 0 :: 0 :: 2 :: 14 :: 0 :: 0 :: 14 :: 0 :: 0 ::
  8 :: 0 :: 1 :: 0 :: 0 :: 14 :: 14 :: 0 :: 0 :: 2 :: 0 :: 0 :: 13 :: 0 :: 0 ::
  13 :: 0 :: 0 :: 15 :: nil.

Definition certificate : Accept Small input (cover :: nil) diagonal.
Proof.
  unshelve refine (checked _ _).
  - apply (DUnpack (a := A) (p := TopF) (DHyp Here)).
    cbn. apply (DWitness (VarT VZ)). cbn. apply (DWitness (VarT VZ)). exact DSame.
  - reflexivity.
Defined.

Definition rewriteProposition {G} (p q : Fm G) : Deriv (EqF p q :: p :: nil) q :=
  DTransport (a := TProp) (x := p) (y := q) (VarT VZ) (DHyp Here) (DHyp (There Here)).

Example overlong : stream (Wide nil) (128 :: 0 :: nil) = None.
Proof. reflexivity. Qed.

Example large : stream (Wide nil) (255 :: 1 :: 128 :: 2 :: nil) = Some (255 :: 256 :: nil).
Proof. reflexivity. Qed.

Section Test.
Context {E : Base} {T : Topos E} (atoms : nat -> Ob E).

Lemma inhabit : Epi (@bang E (atoms 0)) -> Holds (denote atoms cover).
Proof.
  intro epi. apply (proj2 (holdSome (X := One E) (A := atoms 0) trueAt)).
  exists (atoms 0), bang, ident. split. exact epi. apply truePull.
Qed.

Theorem closed {m bs} (p : Fm nil) (cert : Accept m bs (cover :: nil) p) :
    Epi (@bang E (atoms 0)) -> Holds (denote atoms p).
Proof.
  intro epi. apply (semantic cert atoms (One E) (taut atoms nil)).
  split. exact (inhabit epi). exact I.
Qed.

Theorem example : Epi (@bang E (atoms 0)) -> Holds (denote atoms diagonal).
Proof. exact (closed diagonal certificate). Qed.
End Test.

Print Assumptions example.
