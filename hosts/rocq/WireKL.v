(* Generated from TPW/1. Rocq checks the derivation and the complete erasure. *)
Require Import Replay.
Open Scope list_scope.

Definition gamma : Ctx :=
  ((TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 0) (TAtom 1)) :: (TArr (TAtom 1) (TArr
  (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom 1)) :: (TAtom 1) :: (TAtom 1) :: nil).

Definition laws : list (Fm gamma) :=
  ((AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS
  (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS VZ))) (VarT
  VZ))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS
  (VS VZ)))) (VarT (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (VarT
  VZ))))))) :: (AllF (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS VZ)) (VarT (VS (VS (VS (VS (VS (VS
  VZ)))))))) (VarT VZ)) (VarT VZ))) :: (AllF (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS VZ)) (AppT
  (VarT (VS (VS (VS (VS VZ))))) (VarT VZ))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))) ::
  (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS
  (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS (VS VZ)))) (VarT (VS VZ)))) (VarT VZ)) (AppT
  (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS
  VZ))) (VarT VZ))))))) :: (AndF (AllF (a := (TArr (TAtom 0) (TAtom 1))) (ExF (a := (TAtom 1)) (ExF (a
  := (TAtom 1)) (AllF (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (AppT (AppT (VarT
  (VS (VS (VS (VS VZ))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (AppT
  (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT VZ))) (VarT (VS VZ))))))))) (AllF (a := (TAtom 1)) (AllF (a
  := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (ImpF (AllF (a := (TAtom 0)) (EqF (AppT
  (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS
  (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT VZ))) (VarT (VS (VS (VS
  VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS
  (VS (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT VZ))) (VarT (VS
  VZ)))))) (AndF (EqF (VarT (VS (VS (VS VZ)))) (VarT (VS VZ))) (EqF (VarT (VS (VS VZ))) (VarT
  VZ))))))))) :: nil).

Definition conclusion : Fm gamma :=
  (AllF (a := (TAtom 1)) (ImpF (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS VZ)))))
  (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS
  VZ)))))))))) (EqF (VarT VZ) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))).

Definition bytes : Bytes :=
  (84 :: 80 :: 1 :: 6 :: 4 :: 0 :: 1 :: 4 :: 0 :: 1 :: 0 :: 1 :: 4 :: 0 :: 0 :: 0 :: 1 :: 4 :: 0 :: 1 ::
  4 :: 0 :: 1 :: 0 :: 1 :: 4 :: 0 :: 1 :: 0 :: 1 :: 0 :: 1 :: 0 :: 1 :: 5 :: 13 :: 0 :: 1 :: 13 :: 0 ::
  1 :: 13 :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 7 :: 7 :: 0 :: 3 :: 0 :: 1 :: 0 :: 0 :: 7 :: 7
  :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 1 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 0 :: 13 :: 0
  :: 1 :: 8 :: 7 :: 7 :: 0 :: 1 :: 0 :: 6 :: 0 :: 0 :: 0 :: 0 :: 13 :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 1
  :: 7 :: 0 :: 4 :: 0 :: 0 :: 0 :: 0 :: 0 :: 6 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 8 :: 7
  :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 3 :: 0 :: 2 :: 0 :: 1 :: 0 :: 0 :: 7 :: 7 :: 0 :: 3 :: 0 :: 2 :: 7 ::
  7 :: 0 :: 3 :: 0 :: 1 :: 0 :: 0 :: 9 :: 13 :: 4 :: 0 :: 0 :: 0 :: 1 :: 14 :: 0 :: 1 :: 14 :: 0 :: 1 ::
  13 :: 0 :: 0 :: 8 :: 7 :: 0 :: 3 :: 0 :: 0 :: 7 :: 7 :: 0 :: 4 :: 0 :: 2 :: 7 :: 7 :: 0 :: 6 :: 7 :: 0
  :: 5 :: 0 :: 0 :: 0 :: 1 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 11 :: 13
  :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 0 :: 4 :: 7 :: 7 :: 0 :: 7 :: 7 :: 0 :: 6 :: 0 :: 0 :: 0 :: 3 ::
  7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 7 :: 7 :: 0 :: 7 :: 7 :: 0 :: 6 :: 0 :: 0 :: 0 :: 1 :: 9 :: 8 :: 0 :: 3
  :: 0 :: 1 :: 8 :: 0 :: 2 :: 0 :: 0 :: 13 :: 0 :: 1 :: 11 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 4 :: 7
  :: 0 :: 3 :: 0 :: 0 :: 0 :: 1 :: 0 :: 7 :: 8 :: 0 :: 0 :: 0 :: 6 :: 4 :: 13 :: 0 :: 1 :: 8 :: 7 :: 7
  :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 0 :: 6 :: 3 :: 4 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 ::
  13 :: 0 :: 1 :: 11 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 0 :: 4 :: 7 :: 7 :: 0 :: 7 :: 7 :: 0 ::
  6 :: 0 :: 0 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 7 :: 7 :: 0 :: 7 :: 7 :: 0 :: 6 :: 0 :: 0 :: 0
  :: 1 :: 9 :: 8 :: 0 :: 3 :: 0 :: 1 :: 8 :: 0 :: 2 :: 0 :: 0 :: 3 :: 4 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1
  :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 11 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 0 :: 4 :: 7 :: 7 ::
  0 :: 7 :: 7 :: 0 :: 6 :: 0 :: 0 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 7 :: 7 :: 0 :: 7 :: 7 :: 0
  :: 6 :: 0 :: 0 :: 0 :: 1 :: 8 :: 0 :: 2 :: 0 :: 0 :: 3 :: 11 :: 3 :: 4 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7
  :: 0 :: 2 :: 0 :: 7 :: 7 :: 7 :: 0 :: 4 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 1 :: 7 :: 7 :: 0 :: 2 :: 0 ::
  7 :: 7 :: 7 :: 0 :: 4 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 7 :: 12 :: 13 :: 0 :: 1 :: 11 :: 13 :: 0 :: 0
  :: 8 :: 7 :: 7 :: 0 :: 3 :: 0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 7 :: 0 :: 4 :: 0 :: 0 :: 0 :: 2 :: 7 :: 7 ::
  0 :: 3 :: 0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 7 :: 0 :: 4 :: 0 :: 0 :: 0 :: 1 :: 8 :: 0 :: 1 :: 0 :: 0 :: 0
  :: 6 :: 12 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 11 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 4 :: 0 :: 9 ::
  7 :: 7 :: 0 :: 6 :: 7 :: 0 :: 5 :: 0 :: 0 :: 0 :: 3 :: 7 :: 7 :: 0 :: 4 :: 0 :: 2 :: 7 :: 7 :: 0 :: 6
  :: 7 :: 0 :: 5 :: 0 :: 0 :: 0 :: 1 :: 8 :: 0 :: 2 :: 0 :: 0 :: 0 :: 6 :: 12 :: 13 :: 0 :: 1 :: 13 :: 0
  :: 1 :: 13 :: 0 :: 1 :: 11 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 0 :: 10 :: 7 :: 7 :: 0 :: 7 ::
  7 :: 0 :: 6 :: 0 :: 0 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 7 :: 7 :: 0 :: 7 :: 7 :: 0 :: 6 :: 0
  :: 0 :: 0 :: 1 :: 8 :: 0 :: 2 :: 0 :: 0 :: 0 :: 0 :: 12 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 13 :: 0 ::
  1 :: 13 :: 0 :: 1 :: 11 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 6 :: 0 :: 4 :: 7 :: 7 :: 0 :: 8 :: 7 ::
  0 :: 7 :: 0 :: 0 :: 0 :: 3 :: 7 :: 7 :: 0 :: 6 :: 0 :: 2 :: 7 :: 7 :: 0 :: 8 :: 7 :: 0 :: 7 :: 0 :: 0
  :: 0 :: 1 :: 8 :: 0 :: 2 :: 0 :: 0 :: 0 :: 6 :: 0 :: 1 :: 11 :: 16 :: 7 :: 7 :: 0 :: 4 :: 7 :: 0 :: 3
  :: 0 :: 0 :: 0 :: 1 :: 7 :: 7 :: 0 :: 4 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 7 :: 8 :: 7 :: 7 :: 0 :: 3 ::
  0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 2 :: 7 :: 7 :: 0 :: 3 :: 0 :: 8 :: 0 :: 0
  :: 16 :: 0 :: 7 :: 7 :: 7 :: 0 :: 4 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 7 :: 8 :: 7 :: 7 :: 0 :: 5 :: 7
  :: 0 :: 4 :: 0 :: 1 :: 0 :: 2 :: 0 :: 0 :: 16 :: 7 :: 7 :: 0 :: 4 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 7
  :: 0 :: 7 :: 8 :: 0 :: 0 :: 7 :: 7 :: 0 :: 5 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 8 :: 12 :: 13 :: 0 :: 1
  :: 8 :: 7 :: 7 :: 0 :: 5 :: 0 :: 0 :: 0 :: 8 :: 0 :: 8 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 3 :: 15 :: 12
  :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 5 :: 7 :: 0 :: 4 :: 0 :: 0 :: 0 :: 2 :: 0 :: 8 :: 0 :: 0 :: 0
  :: 0 :: 15 :: 11 :: 11 :: 11 :: 11 :: 3 :: 7 :: 8 :: 0 :: 3 :: 0 :: 1 :: 4 :: 13 :: 0 :: 0 :: 8 :: 7
  :: 7 :: 0 :: 5 :: 0 :: 4 :: 7 :: 7 :: 0 :: 7 :: 7 :: 0 :: 6 :: 0 :: 0 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 ::
  0 :: 2 :: 7 :: 7 :: 0 :: 7 :: 7 :: 0 :: 6 :: 0 :: 0 :: 0 :: 1 :: 12 :: 13 :: 0 :: 1 :: 11 :: 13 :: 0
  :: 0 :: 8 :: 7 :: 7 :: 0 :: 6 :: 0 :: 5 :: 7 :: 7 :: 0 :: 8 :: 7 :: 0 :: 7 :: 0 :: 0 :: 0 :: 4 :: 7 ::
  7 :: 0 :: 6 :: 0 :: 3 :: 7 :: 7 :: 0 :: 8 :: 7 :: 0 :: 7 :: 0 :: 0 :: 0 :: 1 :: 9 :: 8 :: 0 :: 4 :: 0
  :: 2 :: 8 :: 0 :: 3 :: 0 :: 0 :: 0 :: 0 :: 12 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 11 :: 13 :: 0 :: 0 ::
  8 :: 7 :: 7 :: 0 :: 7 :: 0 :: 6 :: 7 :: 7 :: 0 :: 9 :: 7 :: 0 :: 8 :: 0 :: 0 :: 0 :: 5 :: 7 :: 7 :: 0
  :: 7 :: 0 :: 2 :: 7 :: 7 :: 0 :: 9 :: 7 :: 0 :: 8 :: 0 :: 0 :: 0 :: 1 :: 9 :: 8 :: 0 :: 5 :: 0 :: 1 ::
  8 :: 0 :: 4 :: 0 :: 0 :: 0 :: 1 :: 12 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 11 :: 13 :: 0
  :: 0 :: 8 :: 7 :: 7 :: 0 :: 8 :: 0 :: 7 :: 7 :: 7 :: 0 :: 10 :: 7 :: 0 :: 9 :: 0 :: 0 :: 0 :: 3 :: 7
  :: 7 :: 0 :: 8 :: 0 :: 2 :: 7 :: 7 :: 0 :: 10 :: 7 :: 0 :: 9 :: 0 :: 0 :: 0 :: 1 :: 9 :: 8 :: 0 :: 6
  :: 0 :: 1 :: 8 :: 0 :: 2 :: 0 :: 0 :: 0 :: 2 :: 12 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 ::
  13 :: 0 :: 1 :: 11 :: 13 :: 0 :: 0 :: 8 :: 7 :: 7 :: 0 :: 9 :: 0 :: 4 :: 7 :: 7 :: 0 :: 11 :: 7 :: 0
  :: 10 :: 0 :: 0 :: 0 :: 3 :: 7 :: 7 :: 0 :: 9 :: 0 :: 2 :: 7 :: 7 :: 0 :: 11 :: 7 :: 0 :: 10 :: 0 :: 0
  :: 0 :: 1 :: 9 :: 8 :: 0 :: 3 :: 0 :: 1 :: 8 :: 0 :: 2 :: 0 :: 0 :: 0 :: 3 :: 0 :: 1 :: 0 :: 0 :: 7 ::
  13 :: 4 :: 0 :: 0 :: 0 :: 1 :: 14 :: 0 :: 1 :: 14 :: 0 :: 1 :: 13 :: 0 :: 0 :: 8 :: 7 :: 0 :: 3 :: 0
  :: 0 :: 7 :: 7 :: 0 :: 4 :: 0 :: 2 :: 7 :: 7 :: 0 :: 6 :: 7 :: 0 :: 5 :: 0 :: 0 :: 0 :: 1 :: 0 :: 5 ::
  11 :: 16 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 8 :: 0 :: 0 :: 0 :: 7 :: 16 :: 7 :: 7 ::
  0 :: 1 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 8
  :: 0 :: 7 :: 0 :: 0 :: 12 :: 13 :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 2 :: 0 :: 7 :: 0 :: 0 :: 0 :: 0 :: 7
  :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 0 :: 1 :: 16 :: 7 :: 7 :: 0 :: 1 :: 7 :: 7 :: 0 :: 1 :: 7 :: 0
  :: 4 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 ::
  3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 1 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 8 :: 0
  :: 7 :: 0 :: 0 :: 16 :: 7 :: 7 :: 0 :: 1 :: 7 :: 0 :: 4 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7
  :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 0 :: 6 :: 8 :: 7 :: 7 :: 0 :: 2 :: 7 :: 7 :: 0 :: 2 :: 7 :: 0 ::
  5 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 7 :: 7 :: 0 :: 4
  :: 0 :: 1 :: 0 :: 7 :: 7 :: 7 :: 0 :: 2 :: 0 :: 0 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 12 :: 13
  :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 2 :: 7 :: 0 :: 5 :: 0 :: 0 :: 0 :: 0 :: 0 :: 7 :: 7 :: 7 :: 0 :: 3 ::
  0 :: 0 :: 0 :: 6 :: 0 :: 2 :: 15 :: 16 :: 7 :: 7 :: 0 :: 1 :: 7 :: 0 :: 4 :: 7 :: 7 :: 0 :: 3 :: 0 ::
  0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 1 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0
  :: 0 :: 6 :: 7 :: 7 :: 0 :: 1 :: 7 :: 7 :: 0 :: 1 :: 7 :: 0 :: 4 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 ::
  6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 8 :: 0 :: 7 :: 0
  :: 0 :: 16 :: 7 :: 7 :: 0 :: 1 :: 7 :: 7 :: 0 :: 1 :: 7 :: 0 :: 4 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0
  :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 ::
  1 :: 7 :: 0 :: 4 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 1 :: 7 :: 7 :: 0 :: 3 :: 0
  :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 8 :: 0 :: 0 :: 7 :: 7 :: 0 :: 2 :: 7 :: 7 ::
  0 :: 2 :: 7 :: 0 :: 5 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7
  :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 12 :: 13 :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 2 :: 7 :: 7 :: 0
  :: 2 :: 7 :: 0 :: 5 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 ::
  0 :: 0 :: 7 :: 7 :: 0 :: 2 :: 7 :: 0 :: 5 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 7 :: 7 :: 0 :: 2
  :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 0 :: 0 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 12 :: 13
  :: 0 :: 1 :: 13 :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 3 :: 7 :: 0 :: 6 :: 7 :: 7 :: 0
  :: 5 :: 0 :: 2 :: 0 :: 8 :: 0 :: 1 :: 0 :: 0 :: 7 :: 7 :: 0 :: 3 :: 7 :: 0 :: 6 :: 7 :: 7 :: 0 :: 5 ::
  0 :: 2 :: 0 :: 8 :: 7 :: 7 :: 0 :: 3 :: 0 :: 1 :: 0 :: 0 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 12
  :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 4 :: 7 :: 7 :: 0 :: 4 :: 0 :: 2
  :: 0 :: 1 :: 0 :: 0 :: 7 :: 7 :: 0 :: 4 :: 0 :: 2 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 0 :: 7 :: 0 ::
  4 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 0 :: 3 :: 15 :: 16 :: 7 :: 7 :: 0 :: 1 :: 7 :: 0 :: 4 ::
  7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 1 :: 7
  :: 0 :: 4 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 1 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 ::
  0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 8 :: 0 :: 7 :: 0 :: 0 :: 16 :: 7 :: 7 :: 0 :: 3 :: 0
  :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 1 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 ::
  0 :: 0 :: 6 :: 8 :: 7 :: 7 :: 0 :: 2 :: 7 :: 0 :: 5 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 7 :: 7
  :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 7 :: 7 :: 0 :: 2 :: 7 :: 0 :: 5 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 ::
  7 :: 0 :: 0 :: 16 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 7 :: 7 :: 0 :: 1 :: 0 :: 6 :: 0 :: 6 :: 7 :: 7 :: 0
  :: 1 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 8 :: 7 :: 7 ::
  0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 0 :: 0 :: 12 :: 13 :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 7 ::
  7 :: 0 :: 2 :: 0 :: 7 :: 0 :: 0 :: 7 :: 7 :: 0 :: 2 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 7 :: 7
  :: 0 :: 4 :: 0 :: 1 :: 0 :: 0 :: 0 :: 6 :: 12 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 5
  :: 0 :: 2 :: 7 :: 7 :: 0 :: 3 :: 0 :: 1 :: 0 :: 0 :: 7 :: 7 :: 0 :: 3 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 ::
  0 :: 1 :: 7 :: 7 :: 0 :: 5 :: 0 :: 2 :: 0 :: 0 :: 0 :: 6 :: 12 :: 13 :: 0 :: 1 :: 13 :: 0 :: 1 :: 13
  :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 6 :: 0 :: 2 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 0 :: 7 :: 7 :: 0 ::
  4 :: 7 :: 7 :: 0 :: 6 :: 0 :: 2 :: 0 :: 1 :: 7 :: 7 :: 0 :: 6 :: 0 :: 2 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0
  :: 16 :: 0 :: 6 :: 7 :: 7 :: 0 :: 1 :: 0 :: 6 :: 0 :: 6 :: 8 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7
  :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 0 :: 16 :: 7 :: 7 :: 0 :: 1 :: 0 :: 6 :: 0 :: 6 :: 0 :: 6 :: 8
  :: 0 :: 0 :: 7 :: 7 :: 0 :: 2 :: 0 :: 7 :: 0 :: 7 :: 12 :: 13 :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 2 :: 0
  :: 7 :: 0 :: 0 :: 0 :: 0 :: 0 :: 6 :: 0 :: 1 :: 15 :: 15 :: 15 :: 16 :: 7 :: 7 :: 0 :: 1 :: 7 :: 0 ::
  4 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 0 :: 6 :: 8 :: 0
  :: 0 :: 7 :: 7 :: 0 :: 2 :: 7 :: 0 :: 5 :: 7 :: 7 :: 0 :: 4 :: 0 :: 1 :: 0 :: 7 :: 7 :: 7 :: 0 :: 4 ::
  0 :: 1 :: 0 :: 7 :: 12 :: 13 :: 0 :: 1 :: 8 :: 7 :: 7 :: 0 :: 2 :: 7 :: 0 :: 5 :: 0 :: 0 :: 0 :: 0 ::
  0 :: 7 :: 7 :: 7 :: 0 :: 3 :: 0 :: 0 :: 0 :: 6 :: 0 :: 2 :: 15 :: 15 :: nil).

Definition stack0 : list (Fm   ((TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 0) (TAtom 1)) :: (TArr (TAtom 1) (TArr
  (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom 1)) :: (TAtom 1) :: (TAtom 1) :: nil)) :=
  ((AllF (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS
  (VS VZ)))))))) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))) :: laws).
Definition stack1 : list (Fm   ((TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 0) (TAtom 1)) :: (TArr (TAtom 1) (TArr
  (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom 1)) :: (TAtom 1) :: (TAtom 1) :: nil)) :=
  ((AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (ImpF
  (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS (VS (VS
  VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS
  VZ))))))) (VarT VZ))) (VarT (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT
  (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS (VS
  (VS (VS VZ))))))) (VarT VZ))) (VarT (VS VZ)))))) (AndF (EqF (VarT (VS (VS (VS VZ)))) (VarT (VS VZ)))
  (EqF (VarT (VS (VS VZ))) (VarT VZ)))))))) :: stack0).
Definition stack2 : list (Fm   ((TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 0) (TAtom 1)) :: (TArr (TAtom 1) (TArr
  (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom 1)) :: (TAtom 1) :: (TAtom 1) :: nil)) :=
  ((AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (ImpF
  (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS (VS (VS
  VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS
  VZ))))))) (VarT VZ))) (VarT (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT
  (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS (VS
  (VS (VS VZ))))))) (VarT VZ))) (VarT (VS VZ)))))) (EqF (VarT (VS (VS VZ))) (VarT VZ))))))) :: stack1).
Definition stack3 : list (Fm   ((TAtom 1) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 0) (TAtom 1)) :: (TArr
  (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom 1)) :: (TAtom 1) :: (TAtom 1) :: nil)) :=
  (wkH (TAtom 1) stack2).
Definition stack4 : list (Fm   ((TAtom 1) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 0) (TAtom 1)) :: (TArr
  (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom 1)) :: (TAtom 1) :: (TAtom 1) :: nil)) :=
  ((AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (VarT (VS (VS (VS VZ))))
  (VarT VZ))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) :: stack3).
Definition stack5 : list (Fm   ((TAtom 0) :: (TAtom 1) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 0) (TAtom 1))
  :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom 1)) :: (TAtom 1) :: (TAtom 1)
  :: nil)) :=
  (wkH (TAtom 0) stack4).
Definition stack6 : list (Fm   ((TAtom 1) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 0) (TAtom 1)) :: (TArr
  (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom 1)) :: (TAtom 1) :: (TAtom 1) :: nil)) :=
  (wkH (TAtom 1) stack1).
Definition stack7 : list (Fm   ((TAtom 1) :: (TAtom 1) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 0) (TAtom 1))
  :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom 1)) :: (TAtom 1) :: (TAtom 1)
  :: nil)) :=
  (wkH (TAtom 1) stack6).
Definition stack8 : list (Fm   ((TAtom 1) :: (TAtom 1) :: (TAtom 1) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 0)
  (TAtom 1)) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom 1)) :: (TAtom 1)
  :: (TAtom 1) :: nil)) :=
  (wkH (TAtom 1) stack7).
Definition stack9 : list (Fm   ((TAtom 1) :: (TAtom 1) :: (TAtom 1) :: (TAtom 1) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) ::
  (TArr (TAtom 0) (TAtom 1)) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom
  1)) :: (TAtom 1) :: (TAtom 1) :: nil)) :=
  (wkH (TAtom 1) stack8).
Definition stack10 : list (Fm   ((TAtom 1) :: (TAtom 1) :: (TAtom 1) :: (TAtom 1) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) ::
  (TArr (TAtom 0) (TAtom 1)) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom
  1)) :: (TAtom 1) :: (TAtom 1) :: nil)) :=
  ((AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS (VS (VS
  VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS
  VZ))))))) (VarT VZ))) (VarT (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT
  (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS (VS
  (VS (VS VZ))))))) (VarT VZ))) (VarT (VS VZ)))))) :: stack9).
Definition stack11 : list (Fm   ((TAtom 1) :: (TArr (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 0) (TAtom 1)) :: (TArr
  (TAtom 1) (TArr (TAtom 1) (TAtom 1))) :: (TArr (TAtom 1) (TAtom 1)) :: (TAtom 1) :: (TAtom 1) :: nil)) :=
  (wkH (TAtom 1) laws).

Definition witness : Deriv laws conclusion :=
  (DMp (H := laws) (p := (AllF (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ))
  (VarT (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (DIntro (H :=
  laws) (DMp (H := stack0) (p := (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1))
  (AllF (a := (TAtom 1)) (ImpF (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS
  VZ)))))) (VarT (VS (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (AppT
  (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT VZ))) (VarT (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS
  (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))
  (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT VZ))) (VarT (VS VZ)))))) (AndF (EqF (VarT (VS (VS
  (VS VZ)))) (VarT (VS VZ))) (EqF (VarT (VS (VS VZ))) (VarT VZ))))))))) (DIntro (H := stack0) (DMp (H :=
  stack1) (p := (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF (a := (TAtom
  1)) (ImpF (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS (VS
  (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS (VS (VS
  (VS VZ))))))) (VarT VZ))) (VarT (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ))))))
  (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS
  (VS (VS (VS VZ))))))) (VarT VZ))) (VarT (VS VZ)))))) (EqF (VarT (VS (VS VZ))) (VarT VZ)))))))) (DIntro
  (H := stack1) (DGen (H := stack2) (DIntro (H := stack3) (DMp (H := stack4) (p := (AllF (a := (TAtom
  0)) (EqF (AppT (AppT (VarT (VS (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (AppT
  (VarT (VS (VS (VS (VS VZ))))) (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ))) (VarT (VS VZ)))) (AppT (AppT
  (VarT (VS (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (AppT (VarT (VS (VS (VS (VS
  VZ))))) (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))))))))
  (DInst (H := stack4) (a := (TAtom 1)) (ImpF (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS
  VZ)))) (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS
  VZ)))))) (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT VZ))) (VarT (VS (VS VZ))))) (AppT (AppT (VarT (VS
  (VS (VS VZ)))) (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT (VS (VS (VS (VS
  (VS VZ)))))) (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT VZ))) (VarT (VS VZ)))))) (EqF (VarT (VS VZ))
  (VarT VZ))) (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (DInst (H := stack4) (a := (TAtom 1)) (AllF (a :=
  (TAtom 1)) (ImpF (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS (VS
  (VS (VS (VS (VS (VS (VS (VS VZ))))))))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (AppT
  (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT VZ))) (VarT (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS
  (VS (VS VZ))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (AppT (VarT
  (VS (VS (VS (VS (VS VZ)))))) (VarT VZ))) (VarT (VS VZ)))))) (EqF (VarT (VS (VS VZ))) (VarT VZ))))
  (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (DInst (H := stack4) (a := (TAtom 1)) (AllF (a := (TAtom 1))
  (AllF (a := (TAtom 1)) (ImpF (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS
  VZ)))))) (VarT (VS (VS (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))))) (AppT (AppT (VarT (VS (VS (VS
  (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT VZ))) (VarT (VS (VS (VS
  VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS
  (VS (VS (VS (VS (VS VZ)))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT VZ))) (VarT (VS
  VZ)))))) (EqF (VarT (VS (VS VZ))) (VarT VZ))))) (VarT VZ) (DInst (H := stack4) (a := (TAtom 1)) (AllF
  (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (ImpF (AllF (a := (TAtom 0)) (EqF (AppT
  (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT (VS (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS
  (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT VZ)))
  (VarT (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT (VS (VS VZ))))
  (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS (VS
  VZ)))))))) (VarT VZ))) (VarT (VS VZ)))))) (EqF (VarT (VS (VS VZ))) (VarT VZ)))))) (VarT (VS (VS (VS
  (VS (VS (VS VZ))))))) (DHyp (H := stack4) (There Here)))))) (DGen (H := stack4) (DTransport (H :=
  stack5) (a := (TAtom 1)) (x := (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (VarT (VS (VS (VS
  VZ)))) (VarT VZ))) (VarT (VS VZ)))) (y := (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (VarT (VS
  (VS (VS VZ)))) (VarT VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (EqF (AppT (AppT (VarT (VS
  (VS (VS VZ)))) (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT (VS (VS (VS (VS
  (VS VZ)))))) (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ)))) (VarT (VS (VS VZ))))) (AppT (AppT
  (VarT (VS (VS (VS VZ)))) (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (VarT VZ))) (DTransport (H
  := stack5) (a := (TAtom 1)) (x := (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (y := (AppT (AppT
  (VarT (VS (VS (VS (VS VZ))))) (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ))) (VarT (VS (VS (VS (VS (VS (VS
  (VS VZ)))))))))) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (AppT (VarT (VS (VS (VS (VS
  VZ))))) (VarT (VS VZ)))) (VarT (VS (VS VZ)))) (VarT VZ)) (DTransport (H := stack5) (a := (TAtom 1)) (x
  := (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ))) (VarT (VS (VS
  (VS (VS (VS (VS (VS VZ)))))))))) (y := (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (EqF (VarT VZ)
  (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))))
  (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ))))))))))) (DInst (H := stack5) (a := (TAtom 1)) (EqF (AppT
  (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ))))))))))
  (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (DHyp (H
  := stack5) (There (There (There Here))))) (DSame (H := stack5))) (DInst (H := stack5) (a := (TAtom 0))
  (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT VZ)))
  (VarT (VS (VS VZ)))) (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (VarT VZ) (DHyp (H := stack5)
  Here))) (DSame (H := stack5)))))))) (DGen (H := stack1) (DGen (H := stack6) (DGen (H := stack7) (DGen
  (H := stack8) (DIntro (H := stack9) (DSecond (H := stack10) (p := (EqF (VarT (VS (VS (VS VZ)))) (VarT
  (VS VZ)))) (DMp (H := stack10) (p := (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS
  VZ)))))) (VarT (VS (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (AppT
  (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT VZ))) (VarT (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS
  (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))
  (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT VZ))) (VarT (VS VZ))))))) (DInst (H := stack10) (a
  := (TAtom 1)) (ImpF (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS VZ)))))))
  (VarT (VS (VS (VS (VS (VS VZ))))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))
  (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT VZ))) (VarT (VS (VS (VS (VS VZ))))))) (AppT
  (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS
  (VS (VS (VS (VS (VS VZ))))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT VZ))) (VarT
  (VS VZ)))))) (AndF (EqF (VarT (VS (VS (VS (VS VZ))))) (VarT (VS (VS VZ)))) (EqF (VarT (VS (VS (VS
  VZ)))) (VarT VZ)))) (VarT VZ) (DInst (H := stack10) (a := (TAtom 1)) (AllF (a := (TAtom 1)) (ImpF
  (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT (VS (VS (VS
  (VS (VS (VS VZ)))))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (VarT
  (VS (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (VarT VZ))) (VarT (VS (VS (VS (VS (VS VZ)))))))) (AppT
  (AppT (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS
  (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (VarT
  VZ))) (VarT (VS VZ)))))) (AndF (EqF (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS VZ))) (EqF (VarT (VS
  (VS (VS (VS VZ))))) (VarT VZ))))) (VarT (VS VZ)) (DInst (H := stack10) (a := (TAtom 1)) (AllF (a :=
  (TAtom 1)) (AllF (a := (TAtom 1)) (ImpF (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS
  (VS (VS (VS (VS VZ))))))))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (AppT (VarT (VS (VS
  (VS (VS (VS (VS (VS (VS (VS (VS VZ))))))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS (VS
  VZ)))))))))) (VarT VZ))) (VarT (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS
  VZ))))))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS (VS (VS
  VZ))))))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (VarT VZ))) (VarT (VS
  VZ)))))) (AndF (EqF (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT (VS VZ))) (EqF (VarT (VS (VS VZ)))
  (VarT VZ)))))) (VarT (VS (VS VZ))) (DInst (H := stack10) (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF
  (a := (TAtom 1)) (AllF (a := (TAtom 1)) (ImpF (AllF (a := (TAtom 0)) (EqF (AppT (AppT (VarT (VS (VS
  (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (VarT (VS (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS
  (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS (VS (VS
  VZ))))))))))) (VarT VZ))) (VarT (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS
  (VS VZ)))))))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS (VS (VS (VS
  VZ)))))))))))) (AppT (VarT (VS (VS (VS (VS (VS (VS (VS (VS (VS (VS VZ))))))))))) (VarT VZ))) (VarT (VS
  VZ)))))) (AndF (EqF (VarT (VS (VS (VS VZ)))) (VarT (VS VZ))) (EqF (VarT (VS (VS VZ))) (VarT VZ)))))))
  (VarT (VS (VS (VS VZ)))) (DHyp (H := stack10) (There Here)))))) (DHyp (H := stack10) Here))))))))))
  (DSecond (H := stack0) (p := (AllF (a := (TArr (TAtom 0) (TAtom 1))) (ExF (a := (TAtom 1)) (ExF (a :=
  (TAtom 1)) (AllF (a := (TAtom 0)) (EqF (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (AppT (AppT (VarT (VS
  (VS (VS (VS VZ))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (AppT
  (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT VZ))) (VarT (VS VZ)))))))))) (DHyp (H := stack0) (There
  (There (There (There (There Here))))))))) (DGen (H := laws) (DTransport (H := stack11) (a := (TAtom
  1)) (x := (VarT (VS (VS (VS (VS (VS (VS VZ)))))))) (y := (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT
  VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))) (EqF (VarT VZ) (VarT (VS (VS (VS (VS (VS (VS (VS
  VZ))))))))) (DTransport (H := stack11) (a := (TAtom 1)) (x := (AppT (AppT (VarT (VS VZ)) (VarT (VS (VS
  (VS (VS (VS (VS VZ)))))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS
  (VS VZ)))))))))) (y := (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS
  VZ))))))))) (EqF (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT VZ)) (DInst (H := stack11) (a :=
  (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (VarT
  VZ)) (VarT VZ)) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS
  VZ)))))))) (DHyp (H := stack11) (There Here))) (DTransport (H := stack11) (a := (TAtom 1)) (x := (AppT
  (AppT (VarT (VS VZ)) (AppT (AppT (VarT (VS VZ)) (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT
  (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT (VS (VS (VS
  VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT (VS (VS (VS VZ))))
  (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (y := (AppT (AppT (VarT (VS VZ)) (VarT (VS (VS
  (VS (VS (VS (VS VZ)))))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS
  (VS VZ)))))))))) (EqF (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT VZ)) (DTransport (H :=
  stack11) (a := (TAtom 1)) (x := (AppT (AppT (VarT (VS VZ)) (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT
  (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT
  (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (y := (VarT (VS (VS (VS (VS
  (VS (VS VZ)))))))) (EqF (AppT (AppT (VarT (VS (VS VZ))) (AppT (AppT (VarT (VS (VS VZ))) (AppT (VarT
  (VS (VS (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT (VS (VS
  (VS (VS (VS (VS (VS VZ))))))))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT (VS
  (VS (VS (VS (VS (VS (VS VZ))))))))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT
  (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT (VS (VS VZ))) (VarT VZ)) (AppT (AppT (VarT
  (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))))) (DInst (H :=
  stack11) (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS VZ))) (AppT (VarT (VS (VS (VS (VS (VS
  VZ)))))) (VarT VZ))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (AppT (VarT (VS
  (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))) (DHyp (H := stack11) (There (There
  Here)))) (DSame (H := stack11))) (DTransport (H := stack11) (a := (TAtom 1)) (x := (AppT (AppT (VarT
  (VS VZ)) (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS
  (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT (VS VZ)) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT
  VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT
  (VS (VS (VS (VS (VS (VS VZ))))))))))) (y := (AppT (AppT (VarT (VS VZ)) (AppT (AppT (VarT (VS VZ))
  (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS
  (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS
  VZ)))))))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS
  VZ)))))))))) (EqF (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT VZ)) (DTransport (H := stack11)
  (a := (TAtom 1)) (x := (AppT (AppT (VarT (VS VZ)) (AppT (AppT (VarT (VS VZ)) (AppT (VarT (VS (VS (VS
  (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))))
  (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT
  (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (y := (AppT (AppT (VarT
  (VS VZ)) (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS
  (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT (VS VZ)) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT
  VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT
  (VS (VS (VS (VS (VS (VS VZ))))))))))) (EqF (VarT VZ) (AppT (AppT (VarT (VS (VS VZ))) (AppT (AppT (VarT
  (VS (VS VZ))) (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT
  (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ)))))
  (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))))) (AppT (AppT (VarT (VS (VS (VS (VS
  VZ))))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))))) (DInst (H := stack11) (a :=
  (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS VZ))) (AppT (AppT (VarT (VS (VS VZ))) (AppT (VarT (VS (VS
  (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS
  (VS (VS (VS VZ))))))))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT (VS (VS (VS
  (VS (VS (VS (VS VZ))))))))))) (VarT VZ)) (AppT (AppT (VarT (VS (VS VZ))) (AppT (VarT (VS (VS (VS (VS
  (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS
  (VS VZ))))))))))) (AppT (AppT (VarT (VS (VS VZ))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS
  VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (VarT VZ)))) (AppT (AppT (VarT (VS (VS (VS VZ))))
  (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))) (DInst (H := stack11) (a := (TAtom 1)) (AllF (a :=
  (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (AppT (VarT
  (VS (VS (VS (VS (VS (VS VZ))))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ))))
  (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))))) (VarT (VS VZ)))) (VarT VZ)) (AppT (AppT (VarT (VS
  (VS (VS VZ)))) (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS
  VZ)))))) (VarT (VS (VS VZ)))) (VarT (VS (VS (VS (VS (VS (VS (VS (VS VZ)))))))))))) (AppT (AppT (VarT
  (VS (VS (VS VZ)))) (VarT (VS VZ))) (VarT VZ))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT
  (VS (VS (VS (VS (VS (VS VZ)))))))) (DInst (H := stack11) (a := (TAtom 1)) (AllF (a := (TAtom 1)) (AllF
  (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS (VS
  VZ))))) (VarT (VS (VS VZ)))) (VarT (VS VZ)))) (VarT VZ)) (AppT (AppT (VarT (VS (VS (VS (VS VZ)))))
  (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT VZ)))))) (AppT
  (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS
  (VS (VS VZ))))))))) (DHyp (H := stack11) (There (There (There Here))))))) (DSame (H := stack11)))
  (DTransport (H := stack11) (a := (TAtom 1)) (x := (AppT (AppT (VarT (VS VZ)) (AppT (VarT (VS (VS (VS
  (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))))
  (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (y := (AppT
  (AppT (VarT (VS VZ)) (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT
  VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT (VS VZ)) (AppT (AppT (VarT (VS (VS
  (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (AppT (VarT (VS (VS (VS VZ))))
  (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))))) (EqF (VarT (VS (VS (VS (VS (VS (VS (VS
  VZ)))))))) (VarT VZ)) (DTransport (H := stack11) (a := (TAtom 1)) (x := (AppT (AppT (VarT (VS (VS (VS
  VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))) (y := (AppT (AppT (VarT (VS VZ)) (AppT
  (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (AppT (VarT
  (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (EqF (AppT (AppT (VarT (VS
  (VS VZ))) (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS
  VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT
  (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT (VS (VS VZ))) (AppT (VarT
  (VS (VS (VS (VS (VS VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT (VS (VS
  (VS (VS (VS (VS (VS VZ))))))))))) (VarT VZ))) (DTransport (H := stack11) (a := (TAtom 1)) (x := (AppT
  (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (AppT (AppT (VarT (VS VZ)) (VarT (VS (VS (VS (VS (VS (VS
  VZ)))))))) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (y := (AppT (AppT (VarT (VS VZ)) (AppT (AppT
  (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (AppT (VarT (VS
  (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (EqF (AppT (AppT (VarT (VS (VS
  (VS (VS VZ))))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (VarT VZ)) (DInst (H :=
  stack11) (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (AppT (AppT
  (VarT (VS (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (VarT VZ))) (AppT (AppT (VarT (VS
  (VS VZ))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS
  VZ)))))))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT VZ)))) (VarT (VS (VS (VS
  (VS (VS (VS VZ))))))) (DInst (H := stack11) (a := (TAtom 1)) (AllF (a := (TAtom 1)) (EqF (AppT (AppT
  (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT (VS
  VZ))) (VarT VZ))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ))))))
  (VarT (VS (VS VZ)))) (VarT (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT (VS (VS
  VZ)))) (VarT VZ))))) (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (DInst (H := stack11) (a := (TAtom 1))
  (AllF (a := (TAtom 1)) (AllF (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS VZ)))))))
  (VarT (VS (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT VZ))) (AppT (AppT
  (VarT (VS (VS (VS (VS VZ))))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT (VS (VS VZ))))
  (VarT (VS VZ)))) (AppT (AppT (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (VarT (VS (VS VZ)))) (VarT
  VZ)))))) (VarT VZ) (DHyp (H := stack11) Here)))) (DTransport (H := stack11) (a := (TAtom 1)) (x :=
  (VarT (VS (VS (VS (VS (VS (VS VZ)))))))) (y := (AppT (AppT (VarT (VS VZ)) (VarT (VS (VS (VS (VS (VS
  (VS VZ)))))))) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))) (EqF (AppT (AppT (VarT (VS (VS (VS (VS
  VZ))))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ))))))))) (AppT (AppT (VarT (VS (VS (VS
  (VS VZ))))) (VarT (VS VZ))) (VarT VZ))) (DTransport (H := stack11) (a := (TAtom 1)) (x := (AppT (AppT
  (VarT (VS VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))) (y
  := (VarT (VS (VS (VS (VS (VS (VS VZ)))))))) (EqF (VarT VZ) (AppT (AppT (VarT (VS (VS VZ))) (VarT (VS
  (VS (VS (VS (VS (VS (VS VZ))))))))) (VarT (VS (VS (VS (VS (VS (VS (VS VZ)))))))))) (DInst (H :=
  stack11) (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS
  VZ))))))))) (VarT VZ)) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))) (DHyp (H := stack11) (There
  Here))) (DSame (H := stack11))) (DSame (H := stack11)))) (DSame (H := stack11))) (DTransport (H :=
  stack11) (a := (TAtom 1)) (x := (AppT (AppT (VarT (VS VZ)) (AppT (VarT (VS (VS (VS (VS VZ))))) (AppT
  (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (AppT (AppT (VarT
  (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ)))))))))) (y := (VarT (VS (VS (VS (VS
  (VS (VS VZ)))))))) (EqF (VarT VZ) (AppT (AppT (VarT (VS (VS VZ))) (AppT (VarT (VS (VS (VS (VS (VS
  VZ)))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS (VS
  VZ))))))))))) (AppT (AppT (VarT (VS (VS (VS (VS VZ))))) (VarT (VS VZ))) (VarT (VS (VS (VS (VS (VS (VS
  (VS VZ))))))))))) (DInst (H := stack11) (a := (TAtom 1)) (EqF (AppT (AppT (VarT (VS (VS VZ))) (AppT
  (VarT (VS (VS (VS (VS (VS VZ)))))) (VarT VZ))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS (VS
  VZ))))))))) (AppT (AppT (VarT (VS (VS (VS VZ)))) (VarT VZ)) (VarT (VS (VS (VS (VS (VS (VS VZ))))))))
  (DHyp (H := stack11) (There (There Here)))) (DSame (H := stack11))))))) (DSame (H := stack11))))).

Definition accepted : Accept bytes laws conclusion.
Proof. refine (checked witness _). reflexivity. Defined.

Theorem interpreted (I : nat -> Type) (r : Env I gamma) :
    Satisfies I laws r -> TrueAt I conclusion r.
Proof. exact (interpret accepted I r). Qed.
Print Assumptions interpreted.
