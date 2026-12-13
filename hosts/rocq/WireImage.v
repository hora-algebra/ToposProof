(* Generated from TPW/1. Rocq checks the derivation and the complete erasure. *)
Require Import Replay.
Open Scope list_scope.

Definition gamma : Ctx :=
  ((TArr (TAtom 0) (TAtom 0)) :: nil).

Definition laws : list (Fm gamma) :=
  ((AllF (a := (TAtom 0)) (EqF (AppT (VarT (VS VZ)) (AppT (VarT (VS VZ)) (VarT VZ))) (AppT (VarT (VS
  VZ)) (VarT VZ)))) :: nil).

Definition conclusion : Fm gamma :=
  (AllF (a := (TAtom 0)) (IffF (ExF (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS VZ))) (VarT VZ)) (VarT (VS
  VZ)))) (EqF (AppT (VarT (VS VZ)) (VarT VZ)) (VarT VZ)))).

Definition bytes : Bytes :=
  (84 :: 80 :: 1 :: 1 :: 4 :: 0 :: 0 :: 0 :: 0 :: 1 :: 13 :: 0 :: 0 :: 8 :: 7 :: 0 :: 1 :: 7 :: 0 :: 1
  :: 0 :: 0 :: 7 :: 0 :: 1 :: 0 :: 0 :: 13 :: 0 :: 0 :: 8 :: 14 :: 0 :: 0 :: 8 :: 7 :: 0 :: 2 :: 0 :: 0
  :: 0 :: 1 :: 8 :: 7 :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 11 :: 22 :: 3 :: 14 :: 14 :: 0 :: 0 :: 8 :: 7 ::
  0 :: 2 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 16 :: 7 :: 0 :: 2 :: 0 :: 0 :: 0 :: 1 :: 8 :: 7 :: 0 :: 3 :: 0
  :: 0 :: 0 :: 0 :: 0 :: 0 :: 12 :: 13 :: 0 :: 0 :: 8 :: 7 :: 0 :: 3 :: 7 :: 0 :: 3 :: 0 :: 0 :: 7 :: 0
  :: 3 :: 0 :: 0 :: 0 :: 0 :: 0 :: 2 :: 3 :: 13 :: 0 :: 0 :: 0 :: 0 :: nil).

Definition stack0 : list (Fm   ((TAtom 0) :: (TArr (TAtom 0) (TAtom 0)) :: nil)) :=
  (wkH (TAtom 0) laws).
Definition stack1 : list (Fm   ((TAtom 0) :: (TArr (TAtom 0) (TAtom 0)) :: nil)) :=
  ((ExF (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS VZ))) (VarT VZ)) (VarT (VS VZ)))) :: stack0).
Definition stack2 : list (Fm   ((TAtom 0) :: (TAtom 0) :: (TArr (TAtom 0) (TAtom 0)) :: nil)) :=
  ((EqF (AppT (VarT (VS (VS VZ))) (VarT VZ)) (VarT (VS VZ))) :: (wkH (TAtom 0) stack1)).
Definition stack3 : list (Fm   ((TAtom 0) :: (TArr (TAtom 0) (TAtom 0)) :: nil)) :=
  ((EqF (AppT (VarT (VS VZ)) (VarT VZ)) (VarT VZ)) :: stack0).

Definition witness : Deriv laws conclusion :=
  (DGen (H := laws) (DEquiv (H := stack0) (DIntro (H := stack0) (DUnpack (H := stack1) (a := (TAtom 0))
  (p := (EqF (AppT (VarT (VS (VS VZ))) (VarT VZ)) (VarT (VS VZ)))) (q := (EqF (AppT (VarT (VS VZ)) (VarT
  VZ)) (VarT VZ))) (DHyp (H := stack1) Here) (DTransport (H := stack2) (a := (TAtom 0)) (x := (AppT
  (VarT (VS (VS VZ))) (VarT VZ))) (y := (VarT (VS VZ))) (EqF (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ))
  (VarT VZ)) (DHyp (H := stack2) Here) (DInst (H := stack2) (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS
  (VS VZ)))) (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ))) (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ))) (VarT
  VZ) (DHyp (H := stack2) (There (There Here))))))) (DIntro (H := stack0) (DWitness (H := stack3) (a :=
  (TAtom 0)) (p := (EqF (AppT (VarT (VS (VS VZ))) (VarT VZ)) (VarT (VS VZ)))) (VarT VZ) (DHyp (H :=
  stack3) Here))))).

Definition accepted : Accept bytes laws conclusion.
Proof. refine (checked witness _). reflexivity. Defined.

Theorem interpreted (I : nat -> Type) (r : Env I gamma) :
    Satisfies I laws r -> TrueAt I conclusion r.
Proof. exact (interpret accepted I r). Qed.
Print Assumptions interpreted.
