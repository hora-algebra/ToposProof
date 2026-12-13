(* Generated from TPW/1. Rocq checks the derivation and the complete erasure. *)
Require Import Replay.
Open Scope list_scope.

Definition gamma : Ctx :=
  ((TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TAtom
  0) :: nil).

Definition laws : list (Fm gamma) :=
  ((AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS VZ))) (VarT (VS (VS (VS VZ))))) (VarT VZ))
  (VarT VZ))) :: (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS VZ)) (VarT VZ)) (VarT VZ)) (VarT (VS
  (VS (VS VZ)))))) :: (AllF (a := (TAtom 0)) (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS
  VZ)))) (AppT (AppT (VarT (VS (VS VZ))) (VarT (VS VZ))) (VarT VZ))) (VarT VZ)) (VarT (VS VZ))))) ::
  (AllF (a := (TAtom 0)) (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS VZ))) (AppT (AppT (VarT
  (VS (VS (VS VZ)))) (VarT (VS VZ))) (VarT VZ))) (VarT VZ)) (VarT (VS VZ))))) :: nil).

Definition conclusion : Fm gamma :=
  (AllF (a := (TArr (TAtom 0) (TAtom 0))) (ImpF (AllF (a := (TAtom 0)) (AllF (a := (TAtom 0)) (EqF (AppT
  (VarT (VS (VS VZ))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT VZ))) (AppT (AppT
  (VarT (VS (VS (VS (VS VZ))))) (AppT (VarT (VS (VS VZ))) (VarT (VS VZ)))) (AppT (VarT (VS (VS VZ)))
  (VarT VZ)))))) (ImpF (AllF (a := (TAtom 0)) (AllF (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS VZ)))
  (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS VZ))) (VarT VZ))) (AppT (AppT (VarT (VS (VS (VS VZ))))
  (AppT (VarT (VS (VS VZ))) (VarT (VS VZ)))) (AppT (VarT (VS (VS VZ))) (VarT VZ)))))) (ImpF (AllF (a :=
  (TAtom 0)) (EqF (AppT (VarT (VS VZ)) (AppT (VarT (VS VZ)) (VarT VZ))) (AppT (VarT (VS VZ)) (VarT
  VZ)))) (AndF (AllF (a := (TAtom 0)) (AndF (AndF (EqF (AppT (VarT (VS VZ)) (AppT (AppT (VarT (VS (VS
  VZ))) (VarT VZ)) (AppT (VarT (VS VZ)) (VarT VZ)))) (VarT (VS (VS (VS (VS VZ)))))) (EqF (AppT (VarT (VS
  VZ)) (AppT (VarT (VS VZ)) (VarT VZ))) (AppT (VarT (VS VZ)) (VarT VZ)))) (EqF (AppT (AppT (VarT (VS (VS
  (VS VZ)))) (AppT (AppT (VarT (VS (VS VZ))) (VarT VZ)) (AppT (VarT (VS VZ)) (VarT VZ)))) (AppT (VarT
  (VS VZ)) (VarT VZ))) (VarT VZ)))) (AllF (a := (TAtom 0)) (AllF (a := (TAtom 0)) (ImpF (EqF (AppT (VarT
  (VS (VS VZ))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS VZ))))))) (ImpF (EqF (AppT (VarT (VS (VS VZ)))
  (VarT VZ)) (VarT VZ)) (AndF (EqF (AppT (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS
  (VS VZ))))) (VarT (VS VZ))) (VarT VZ))) (AppT (VarT (VS (VS VZ))) (AppT (AppT (VarT (VS (VS (VS (VS
  VZ))))) (VarT (VS VZ))) (VarT VZ)))) (VarT (VS VZ))) (EqF (AppT (VarT (VS (VS VZ))) (AppT (AppT (VarT
  (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT VZ))) (VarT VZ)))))))))))).

Definition bytes : Bytes :=
  (84 :: 80 :: 1 :: 3 :: 4 :: 0 :: 0 :: 4 :: 0 :: 0 :: 0 :: 0 :: 4 :: 0 :: 0 :: 4 :: 0 :: 0 :: 0 :: 0 ::
  0 :: 0 :: 4 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 2 :: 0 :: 3 :: 0 :: 0 :: 0 :: 0 :: 13 :: 0 :: 0 ::
  8 :: 7 :: 7 :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 0 :: 3 :: 13 :: 0 :: 0 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 ::
  0 :: 3 :: 7 :: 7 :: 0 :: 2 :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 0 :: 1 :: 13 :: 0 :: 0 :: 13 :: 0 :: 0 ::
  8 :: 7 :: 7 :: 0 :: 2 :: 7 :: 7 :: 0 :: 3 :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 0 :: 1 :: 13 :: 4 :: 0 :: 0
  :: 0 :: 0 :: 11 :: 13 :: 0 :: 0 :: 13 :: 0 :: 0 :: 8 :: 7 :: 0 :: 2 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0
  :: 0 :: 7 :: 7 :: 0 :: 4 :: 7 :: 0 :: 2 :: 0 :: 1 :: 7 :: 0 :: 2 :: 0 :: 0 :: 11 :: 13 :: 0 :: 0 :: 13
  :: 0 :: 0 :: 8 :: 7 :: 0 :: 2 :: 7 :: 7 :: 0 :: 3 :: 0 :: 1 :: 0 :: 0 :: 7 :: 7 :: 0 :: 3 :: 7 :: 0 ::
  2 :: 0 :: 1 :: 7 :: 0 :: 2 :: 0 :: 0 :: 11 :: 13 :: 0 :: 0 :: 8 :: 7 :: 0 :: 1 :: 7 :: 0 :: 1 :: 0 ::
  0 :: 7 :: 0 :: 1 :: 0 :: 0 :: 9 :: 13 :: 0 :: 0 :: 9 :: 9 :: 8 :: 7 :: 0 :: 1 :: 7 :: 7 :: 0 :: 2 :: 0
  :: 0 :: 7 :: 0 :: 1 :: 0 :: 0 :: 0 :: 4 :: 8 :: 7 :: 0 :: 1 :: 7 :: 0 :: 1 :: 0 :: 0 :: 7 :: 0 :: 1 ::
  0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 2 :: 0 :: 0 :: 7 :: 0 :: 1 :: 0 :: 0 :: 7 :: 0 :: 1
  :: 0 :: 0 :: 0 :: 0 :: 13 :: 0 :: 0 :: 13 :: 0 :: 0 :: 11 :: 8 :: 7 :: 0 :: 2 :: 0 :: 1 :: 0 :: 5 ::
  11 :: 8 :: 7 :: 0 :: 2 :: 0 :: 0 :: 0 :: 0 :: 9 :: 8 :: 7 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1
  :: 0 :: 0 :: 7 :: 0 :: 2 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 8 :: 7 :: 0 :: 2 :: 7 ::
  7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 11 :: 3 :: 3 :: 3 :: 5 :: 11 :: 5 :: 5 :: 16 :: 7 :: 7 ::
  0 :: 2 :: 7 :: 0 :: 1 :: 0 :: 0 :: 7 :: 0 :: 1 :: 0 :: 0 :: 0 :: 4 :: 8 :: 7 :: 0 :: 2 :: 7 :: 7 :: 0
  :: 3 :: 0 :: 1 :: 7 :: 0 :: 2 :: 0 :: 1 :: 0 :: 0 :: 12 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 3 :: 0
  :: 0 :: 0 :: 0 :: 0 :: 5 :: 7 :: 0 :: 1 :: 0 :: 0 :: 0 :: 4 :: 16 :: 7 :: 7 :: 0 :: 2 :: 7 :: 0 :: 1
  :: 0 :: 0 :: 7 :: 0 :: 1 :: 7 :: 0 :: 1 :: 0 :: 0 :: 7 :: 7 :: 0 :: 2 :: 7 :: 0 :: 1 :: 0 :: 0 :: 7 ::
  0 :: 1 :: 0 :: 0 :: 8 :: 7 :: 0 :: 2 :: 7 :: 7 :: 0 :: 3 :: 0 :: 1 :: 7 :: 0 :: 2 :: 0 :: 1 :: 0 :: 0
  :: 16 :: 7 :: 0 :: 1 :: 7 :: 0 :: 1 :: 0 :: 0 :: 7 :: 0 :: 1 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 3 :: 7
  :: 0 :: 2 :: 0 :: 1 :: 7 :: 0 :: 2 :: 7 :: 0 :: 2 :: 0 :: 1 :: 7 :: 7 :: 0 :: 3 :: 7 :: 0 :: 2 :: 0 ::
  1 :: 0 :: 0 :: 12 :: 13 :: 0 :: 0 :: 8 :: 7 :: 0 :: 2 :: 7 :: 0 :: 2 :: 0 :: 0 :: 7 :: 0 :: 2 :: 0 ::
  0 :: 0 :: 0 :: 0 :: 0 :: 15 :: 12 :: 13 :: 0 :: 0 :: 8 :: 7 :: 0 :: 2 :: 7 :: 7 :: 0 :: 3 :: 0 :: 1 ::
  0 :: 0 :: 7 :: 7 :: 0 :: 3 :: 7 :: 0 :: 2 :: 0 :: 1 :: 7 :: 0 :: 2 :: 0 :: 0 :: 7 :: 0 :: 1 :: 0 :: 0
  :: 12 :: 13 :: 0 :: 0 :: 13 :: 0 :: 0 :: 8 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 0 :: 7
  :: 7 :: 0 :: 4 :: 7 :: 0 :: 3 :: 0 :: 1 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 0 :: 0 :: 1 :: 12 :: 13 :: 0
  :: 0 :: 8 :: 7 :: 0 :: 2 :: 7 :: 0 :: 2 :: 0 :: 0 :: 7 :: 0 :: 2 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 12
  :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 4 :: 7 :: 7 :: 0 :: 3 :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 0 :: 1
  :: 7 :: 0 :: 1 :: 0 :: 0 :: 12 :: 13 :: 0 :: 0 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 7 :: 7 :: 0
  :: 4 :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 5 :: 11 :: 11 :: 3 :: 3 :: 5 :: 16 :: 7
  :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 4 ::
  7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 1 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 1 :: 0 :: 0
  :: 12 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 4 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 0 :: 0 :: 0 :: 0
  :: 2 :: 0 :: 0 :: 12 :: 13 :: 0 :: 0 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 7 :: 7 :: 0 :: 6 :: 0
  :: 1 :: 0 :: 0 :: 0 :: 0 :: 0 :: 1 :: 0 :: 1 :: 0 :: 8 :: 16 :: 7 :: 0 :: 2 :: 7 :: 7 :: 0 :: 4 :: 0
  :: 1 :: 0 :: 0 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 4 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 1 :: 7 :: 0 ::
  3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 1 :: 7 :: 7 :: 0 :: 4 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 1
  :: 0 :: 0 :: 16 :: 7 :: 0 :: 2 :: 0 :: 0 :: 0 :: 0 :: 8 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2
  :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 16 :: 7 :: 7 :: 0 :: 4 :: 0 :: 5 :: 7 :: 0 :: 2 :: 0 :: 0 :: 7 :: 0
  :: 2 :: 0 :: 0 :: 8 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 1 :: 0 :: 0 :: 12 :: 13 :: 0
  :: 0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 0 :: 6 :: 0 :: 0 :: 0 :: 0 :: 7 :: 0 :: 2 :: 0 :: 0 :: 0 :: 5 :: 16
  :: 7 :: 7 :: 0 :: 4 :: 7 :: 0 :: 2 :: 0 :: 1 :: 7 :: 0 :: 2 :: 0 :: 0 :: 7 :: 7 :: 0 :: 4 :: 0 :: 5 ::
  7 :: 0 :: 2 :: 0 :: 0 :: 8 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 1 :: 0 :: 0 :: 16 :: 7
  :: 0 :: 2 :: 0 :: 1 :: 0 :: 5 :: 8 :: 7 :: 7 :: 0 :: 5 :: 7 :: 0 :: 3 :: 0 :: 2 :: 7 :: 0 :: 3 :: 0 ::
  1 :: 7 :: 7 :: 0 :: 5 :: 0 :: 0 :: 7 :: 0 :: 3 :: 0 :: 1 :: 0 :: 1 :: 15 :: 12 :: 13 :: 0 :: 0 :: 8 ::
  7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 0 :: 7 :: 7 :: 0 :: 5 :: 7 :: 0 :: 3 :: 0 :: 2 :: 7
  :: 0 :: 3 :: 0 :: 0 :: 0 :: 0 :: 12 :: 13 :: 0 :: 0 :: 13 :: 0 :: 0 :: 8 :: 7 :: 0 :: 4 :: 7 :: 7 :: 0
  :: 6 :: 0 :: 1 :: 0 :: 0 :: 7 :: 7 :: 0 :: 6 :: 7 :: 0 :: 4 :: 0 :: 1 :: 7 :: 0 :: 4 :: 0 :: 0 :: 0 ::
  1 :: 0 :: 4 :: 15 :: 16 :: 7 :: 0 :: 2 :: 0 :: 0 :: 0 :: 0 :: 8 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 ::
  0 :: 2 :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 16 :: 7 :: 7 :: 0 :: 4 :: 0 :: 5 :: 7 :: 0 :: 2 :: 0 :: 0 :: 7
  :: 0 :: 2 :: 0 :: 0 :: 8 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 1 :: 0 :: 0 :: 12 :: 13
  :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 0 :: 6 :: 0 :: 0 :: 0 :: 0 :: 7 :: 0 :: 2 :: 0 :: 0 :: 0 :: 5 ::
  16 :: 7 :: 7 :: 0 :: 4 :: 7 :: 0 :: 2 :: 0 :: 1 :: 7 :: 0 :: 2 :: 0 :: 0 :: 7 :: 7 :: 0 :: 4 :: 0 :: 5
  :: 7 :: 0 :: 2 :: 0 :: 0 :: 8 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 1 :: 0 :: 0 :: 16
  :: 7 :: 0 :: 2 :: 0 :: 1 :: 0 :: 5 :: 8 :: 7 :: 7 :: 0 :: 5 :: 7 :: 0 :: 3 :: 0 :: 2 :: 7 :: 0 :: 3 ::
  0 :: 1 :: 7 :: 7 :: 0 :: 5 :: 0 :: 0 :: 7 :: 0 :: 3 :: 0 :: 1 :: 0 :: 1 :: 15 :: 12 :: 13 :: 0 :: 0 ::
  8 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 0 :: 7 :: 7 :: 0 :: 5 :: 7 :: 0 :: 3 :: 0 :: 2
  :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 0 :: 12 :: 13 :: 0 :: 0 :: 13 :: 0 :: 0 :: 8 :: 7 :: 0 :: 4 :: 7 :: 7
  :: 0 :: 6 :: 0 :: 1 :: 0 :: 0 :: 7 :: 7 :: 0 :: 6 :: 7 :: 0 :: 4 :: 0 :: 1 :: 7 :: 0 :: 4 :: 0 :: 0 ::
  0 :: 1 :: 0 :: 4 :: nil).

Definition stack0 : list (Fm   ((TArr (TAtom 0) (TAtom 0)) :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TArr (TAtom 0) (TArr
  (TAtom 0) (TAtom 0))) :: (TAtom 0) :: nil)) :=
  (wkH (TArr (TAtom 0) (TAtom 0)) laws).
Definition stack1 : list (Fm   ((TArr (TAtom 0) (TAtom 0)) :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TArr (TAtom 0) (TArr
  (TAtom 0) (TAtom 0))) :: (TAtom 0) :: nil)) :=
  ((AllF (a := (TAtom 0)) (AllF (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS VZ))) (AppT (AppT (VarT (VS
  (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT VZ))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (VarT
  (VS (VS VZ))) (VarT (VS VZ)))) (AppT (VarT (VS (VS VZ))) (VarT VZ)))))) :: stack0).
Definition stack2 : list (Fm   ((TArr (TAtom 0) (TAtom 0)) :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TArr (TAtom 0) (TArr
  (TAtom 0) (TAtom 0))) :: (TAtom 0) :: nil)) :=
  ((AllF (a := (TAtom 0)) (AllF (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS VZ))) (AppT (AppT (VarT (VS
  (VS (VS VZ)))) (VarT (VS VZ))) (VarT VZ))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (AppT (VarT (VS (VS
  VZ))) (VarT (VS VZ)))) (AppT (VarT (VS (VS VZ))) (VarT VZ)))))) :: stack1).
Definition stack3 : list (Fm   ((TArr (TAtom 0) (TAtom 0)) :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TArr (TAtom 0) (TArr
  (TAtom 0) (TAtom 0))) :: (TAtom 0) :: nil)) :=
  ((AllF (a := (TAtom 0)) (EqF (AppT (VarT (VS VZ)) (AppT (VarT (VS VZ)) (VarT VZ))) (AppT (VarT (VS
  VZ)) (VarT VZ)))) :: stack2).
Definition stack4 : list (Fm   ((TAtom 0) :: (TArr (TAtom 0) (TAtom 0)) :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TArr
  (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TAtom 0) :: nil)) :=
  (wkH (TAtom 0) stack3).
Definition stack5 : list (Fm   ((TAtom 0) :: (TArr (TAtom 0) (TAtom 0)) :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TArr
  (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TAtom 0) :: nil)) :=
  (wkH (TAtom 0) stack3).
Definition stack6 : list (Fm   ((TAtom 0) :: (TAtom 0) :: (TArr (TAtom 0) (TAtom 0)) :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0)))
  :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TAtom 0) :: nil)) :=
  (wkH (TAtom 0) stack5).
Definition stack7 : list (Fm   ((TAtom 0) :: (TAtom 0) :: (TArr (TAtom 0) (TAtom 0)) :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0)))
  :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TAtom 0) :: nil)) :=
  ((EqF (AppT (VarT (VS (VS VZ))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS VZ))))))) :: stack6).
Definition stack8 : list (Fm   ((TAtom 0) :: (TAtom 0) :: (TArr (TAtom 0) (TAtom 0)) :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0)))
  :: (TArr (TAtom 0) (TArr (TAtom 0) (TAtom 0))) :: (TAtom 0) :: nil)) :=
  ((EqF (AppT (VarT (VS (VS VZ))) (VarT VZ)) (VarT VZ)) :: stack7).

Definition witness : Deriv laws conclusion :=
  (DGen (H := laws) (DIntro (H := stack0) (DIntro (H := stack1) (DIntro (H := stack2) (DBoth (H :=
  stack3) (DGen (H := stack3) (DBoth (H := stack4) (DBoth (H := stack4) (DTransport (H := stack4) (a :=
  (TAtom 0)) (x := (AppT (AppT (VarT (VS (VS VZ))) (AppT (VarT (VS VZ)) (VarT VZ))) (AppT (VarT (VS VZ))
  (VarT VZ)))) (y := (VarT (VS (VS (VS (VS VZ)))))) (EqF (AppT (VarT (VS (VS VZ))) (AppT (AppT (VarT (VS
  (VS (VS VZ)))) (VarT (VS VZ))) (AppT (VarT (VS (VS VZ))) (VarT (VS VZ))))) (VarT VZ)) (DInst (H :=
  stack4) (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT VZ)) (VarT (VS (VS
  (VS (VS (VS VZ))))))) (AppT (VarT (VS VZ)) (VarT VZ)) (DHyp (H := stack4) (There (There (There (There
  Here)))))) (DTransport (H := stack4) (a := (TAtom 0)) (x := (AppT (AppT (VarT (VS (VS VZ))) (AppT
  (VarT (VS VZ)) (VarT VZ))) (AppT (VarT (VS VZ)) (AppT (VarT (VS VZ)) (VarT VZ))))) (y := (AppT (AppT
  (VarT (VS (VS VZ))) (AppT (VarT (VS VZ)) (VarT VZ))) (AppT (VarT (VS VZ)) (VarT VZ)))) (EqF (AppT
  (VarT (VS (VS VZ))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS VZ))) (AppT (VarT (VS (VS VZ)))
  (VarT (VS VZ))))) (VarT VZ)) (DTransport (H := stack4) (a := (TAtom 0)) (x := (AppT (VarT (VS VZ))
  (AppT (VarT (VS VZ)) (VarT VZ)))) (y := (AppT (VarT (VS VZ)) (VarT VZ))) (EqF (AppT (AppT (VarT (VS
  (VS (VS VZ)))) (AppT (VarT (VS (VS VZ))) (VarT (VS VZ)))) (AppT (VarT (VS (VS VZ))) (AppT (VarT (VS
  (VS VZ))) (VarT (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (AppT (VarT (VS (VS VZ))) (VarT (VS
  VZ)))) (VarT VZ))) (DInst (H := stack4) (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS VZ))) (AppT (VarT
  (VS (VS VZ))) (VarT VZ))) (AppT (VarT (VS (VS VZ))) (VarT VZ))) (VarT VZ) (DHyp (H := stack4) Here))
  (DSame (H := stack4))) (DInst (H := stack4) (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS VZ))) (AppT
  (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS VZ))) (VarT VZ))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (AppT
  (VarT (VS (VS VZ))) (VarT (VS VZ)))) (AppT (VarT (VS (VS VZ))) (VarT VZ)))) (AppT (VarT (VS VZ)) (VarT
  VZ)) (DInst (H := stack4) (a := (TAtom 0)) (AllF (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS (VS VZ))))
  (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT VZ))) (AppT (AppT (VarT (VS (VS (VS
  (VS VZ))))) (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS VZ)))) (AppT (VarT (VS (VS (VS VZ)))) (VarT
  VZ))))) (VarT VZ) (DHyp (H := stack4) (There Here)))))) (DInst (H := stack4) (a := (TAtom 0)) (EqF
  (AppT (VarT (VS (VS VZ))) (AppT (VarT (VS (VS VZ))) (VarT VZ))) (AppT (VarT (VS (VS VZ))) (VarT VZ)))
  (VarT VZ) (DHyp (H := stack4) Here))) (DInst (H := stack4) (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS
  (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS VZ))) (VarT VZ))) (VarT VZ)) (VarT
  (VS VZ))) (AppT (VarT (VS VZ)) (VarT VZ)) (DInst (H := stack4) (a := (TAtom 0)) (AllF (a := (TAtom 0))
  (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT
  (VS VZ))) (VarT VZ))) (VarT VZ)) (VarT (VS VZ)))) (VarT VZ) (DHyp (H := stack4) (There (There (There
  (There (There Here)))))))))) (DGen (H := stack3) (DGen (H := stack5) (DIntro (H := stack6) (DIntro (H
  := stack7) (DBoth (H := stack8) (DTransport (H := stack8) (a := (TAtom 0)) (x := (AppT (AppT (VarT (VS
  (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT VZ))) (VarT VZ))) (y :=
  (VarT (VS VZ))) (EqF (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS
  VZ)))))) (VarT (VS (VS VZ)))) (VarT (VS VZ)))) (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS
  (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (VarT (VS VZ))))) (VarT VZ)) (DInst (H := stack8) (a :=
  (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS
  VZ)))))) (VarT (VS (VS VZ)))) (VarT VZ))) (VarT VZ)) (VarT (VS (VS VZ)))) (VarT VZ) (DInst (H :=
  stack8) (a := (TAtom 0)) (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ))))))
  (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT (VS VZ))) (VarT VZ))) (VarT VZ)) (VarT (VS
  VZ)))) (VarT (VS VZ)) (DHyp (H := stack8) (There (There (There (There (There (There (There (There
  Here))))))))))) (DTransport (H := stack8) (a := (TAtom 0)) (x := (AppT (VarT (VS (VS VZ))) (AppT (AppT
  (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT VZ)))) (y := (VarT VZ)) (EqF (AppT (AppT (VarT (VS
  (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (VarT (VS
  VZ)))) (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS
  VZ)))) (VarT (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS (VS
  (VS VZ)))))) (VarT (VS (VS VZ)))) (VarT (VS VZ)))) (VarT VZ))) (DTransport (H := stack8) (a := (TAtom
  0)) (x := (AppT (VarT (VS (VS VZ))) (VarT VZ))) (y := (VarT VZ)) (EqF (AppT (VarT (VS (VS (VS VZ))))
  (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (VarT (VS VZ)))) (VarT VZ)) (DHyp
  (H := stack8) Here) (DTransport (H := stack8) (a := (TAtom 0)) (x := (AppT (AppT (VarT (VS (VS (VS (VS
  VZ))))) (VarT (VS (VS (VS (VS (VS VZ))))))) (AppT (VarT (VS (VS VZ))) (VarT VZ)))) (y := (AppT (VarT
  (VS (VS VZ))) (VarT VZ))) (EqF (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS
  VZ)))))) (VarT (VS (VS VZ)))) (VarT (VS VZ)))) (VarT VZ)) (DInst (H := stack8) (a := (TAtom 0)) (EqF
  (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT VZ))
  (VarT VZ)) (AppT (VarT (VS (VS VZ))) (VarT VZ)) (DHyp (H := stack8) (There (There (There (There (There
  Here))))))) (DTransport (H := stack8) (a := (TAtom 0)) (x := (AppT (AppT (VarT (VS (VS (VS (VS VZ)))))
  (AppT (VarT (VS (VS VZ))) (VarT (VS VZ)))) (AppT (VarT (VS (VS VZ))) (VarT VZ)))) (y := (AppT (AppT
  (VarT (VS (VS (VS (VS VZ))))) (VarT (VS (VS (VS (VS (VS VZ))))))) (AppT (VarT (VS (VS VZ))) (VarT
  VZ)))) (EqF (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS
  (VS VZ)))) (VarT (VS VZ)))) (VarT VZ)) (DTransport (H := stack8) (a := (TAtom 0)) (x := (AppT (VarT
  (VS (VS VZ))) (VarT (VS VZ)))) (y := (VarT (VS (VS (VS (VS (VS VZ))))))) (EqF (AppT (AppT (VarT (VS
  (VS (VS (VS (VS VZ)))))) (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS (VS VZ))))) (AppT (VarT (VS (VS (VS
  VZ)))) (VarT (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT VZ)) (AppT (VarT (VS (VS
  (VS VZ)))) (VarT (VS VZ))))) (DHyp (H := stack8) (There Here)) (DSame (H := stack8))) (DInst (H :=
  stack8) (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS
  VZ)))))) (VarT (VS (VS VZ)))) (VarT VZ))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (AppT (VarT
  (VS (VS (VS VZ)))) (VarT (VS (VS VZ))))) (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)))) (VarT VZ) (DInst
  (H := stack8) (a := (TAtom 0)) (AllF (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT
  (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT (VS VZ))) (VarT VZ))) (AppT (AppT (VarT (VS (VS
  (VS (VS (VS (VS VZ))))))) (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ)))) (AppT (VarT (VS (VS (VS
  (VS VZ))))) (VarT VZ))))) (VarT (VS VZ)) (DHyp (H := stack8) (There (There (There (There
  Here)))))))))) (DSame (H := stack8)))) (DTransport (H := stack8) (a := (TAtom 0)) (x := (AppT (VarT
  (VS (VS VZ))) (VarT VZ))) (y := (VarT VZ)) (EqF (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS
  (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (VarT (VS VZ)))) (VarT VZ)) (DHyp (H := stack8) Here)
  (DTransport (H := stack8) (a := (TAtom 0)) (x := (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS
  (VS (VS (VS (VS VZ))))))) (AppT (VarT (VS (VS VZ))) (VarT VZ)))) (y := (AppT (VarT (VS (VS VZ))) (VarT
  VZ))) (EqF (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS
  VZ)))) (VarT (VS VZ)))) (VarT VZ)) (DInst (H := stack8) (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS
  (VS (VS (VS (VS VZ)))))) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT VZ)) (VarT VZ)) (AppT (VarT
  (VS (VS VZ))) (VarT VZ)) (DHyp (H := stack8) (There (There (There (There (There Here)))))))
  (DTransport (H := stack8) (a := (TAtom 0)) (x := (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (VarT
  (VS (VS VZ))) (VarT (VS VZ)))) (AppT (VarT (VS (VS VZ))) (VarT VZ)))) (y := (AppT (AppT (VarT (VS (VS
  (VS (VS VZ))))) (VarT (VS (VS (VS (VS (VS VZ))))))) (AppT (VarT (VS (VS VZ))) (VarT VZ)))) (EqF (AppT
  (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (VarT (VS
  VZ)))) (VarT VZ)) (DTransport (H := stack8) (a := (TAtom 0)) (x := (AppT (VarT (VS (VS VZ))) (VarT (VS
  VZ)))) (y := (VarT (VS (VS (VS (VS (VS VZ))))))) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ))))))
  (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS (VS VZ))))) (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS VZ))))
  (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT VZ)) (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS
  VZ))))) (DHyp (H := stack8) (There Here)) (DSame (H := stack8))) (DInst (H := stack8) (a := (TAtom 0))
  (EqF (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS
  VZ)))) (VarT VZ))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (AppT (VarT (VS (VS (VS VZ)))) (VarT
  (VS (VS VZ))))) (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)))) (VarT VZ) (DInst (H := stack8) (a :=
  (TAtom 0)) (AllF (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS
  (VS (VS (VS (VS VZ))))))) (VarT (VS VZ))) (VarT VZ))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS
  VZ))))))) (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ)))) (AppT (VarT (VS (VS (VS (VS VZ)))))
  (VarT VZ))))) (VarT (VS VZ)) (DHyp (H := stack8) (There (There (There (There Here)))))))))))))))))))).

Definition accepted : Accept bytes laws conclusion.
Proof. refine (checked witness _). reflexivity. Defined.

Theorem interpreted (I : nat -> Type) (r : Env I gamma) :
    Satisfies I laws r -> TrueAt I conclusion r.
Proof. exact (interpret accepted I r). Qed.
Print Assumptions interpreted.
