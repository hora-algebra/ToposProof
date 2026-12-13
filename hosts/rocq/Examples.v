Require Import Replay WireImage WireKL WireSplit.
Open Scope list_scope.

Definition empty (U : nat -> Type) : Env U nil := fun _ v => match v with end.

Definition action (X : Type) (e : X -> X) : Env (fun _ => X) WireImage.gamma :=
  extend (fun _ => X) (a := TArr (TAtom 0) (TAtom 0)) (empty (fun _ => X)) e.

Theorem image_fixed (X : Type) (e : X -> X) (idem : forall x, e (e x) = e x) :
    forall y, (exists x, e x = y) <-> e y = y.
Proof.
  apply (WireImage.interpreted (fun _ => X) (action X e)).
  exact (conj idem I).
Qed.

Module KL.
Section Line.
Variable D R : Type.
Variable add : R -> R -> R.
Variable inc : D -> R.
Variable mul : R -> R -> R.
Variable neg : R -> R.
Variable u z : R.

Definition types (n : nat) := match n with O => D | S _ => R end.
Definition line := TAtom 1.
Definition binop := TArr line (TArr line line).

Definition ops : Env types WireKL.gamma :=
  extend types (a := binop)
  (extend types (a := TArr (TAtom 0) line)
  (extend types (a := binop)
  (extend types (a := TArr line line)
  (extend types (a := line)
  (extend types (a := line) (empty types) z) u) neg) mul) inc) add.

Theorem cancel (law : Satisfies types WireKL.laws ops) :
  forall b : R, (forall d : D, mul (inc d) b = z) -> b = z.
Proof. exact (WireKL.interpreted types ops law). Qed.
End Line.
End KL.

Theorem no_negation_model :
  ~ Satisfies (fun _ => bool) WireImage.laws (action bool negb).
Proof.
  intros [h _]. specialize (h false). discriminate h.
Qed.

Theorem no_proof_without_law : Deriv nil WireImage.conclusion -> False.
Proof.
  intro d.
  pose proof (sound (fun _ => bool) d (action bool negb) I) as h.
  pose proof (proj1 (h true) (ex_intro _ false eq_refl)) as impossible.
  discriminate impossible.
Qed.

Example bad_opcode :
  decode (84 :: 80 :: 1 :: 0 :: 0 :: 2 :: 255 :: nil) = None.
Proof. reflexivity. Qed.

Example trailing :
  decode (84 :: 80 :: 1 :: 0 :: 0 :: 2 :: 1 :: 0 :: nil) = None.
Proof. reflexivity. Qed.

Example truncated :
  decode (84 :: 80 :: 1 :: 0 :: 0 :: 2 :: nil) = None.
Proof. reflexivity. Qed.

Example wrong_version :
  decode (84 :: 80 :: 2 :: 0 :: 0 :: 2 :: 1 :: nil) = None.
Proof. reflexivity. Qed.

Example wrong_rule :
  decode (84 :: 80 :: 1 :: 0 :: 0 :: 2 :: 15 :: nil) <>
  Some (erase (@DTruth nil nil)).
Proof. discriminate. Qed.

Print Assumptions image_fixed.
Print Assumptions KL.cancel.
Print Assumptions no_proof_without_law.

Module Split.
Section Additive.
Variable V : Type.
Variables sub add : V -> V -> V.
Variable z : V.
Definition types (_ : nat) := V.
Definition vector := TAtom 0.
Definition binop := TArr vector (TArr vector vector).
Definition ops : Env types WireSplit.gamma :=
  extend types (a := binop)
  (extend types (a := binop)
  (extend types (a := vector) (empty types) z) add) sub.

Theorem inverse
  (a : forall x, add z x = x) (b : forall x, sub x x = z)
  (c : forall x y, add (sub x y) y = x)
  (d : forall x y, sub (add x y) y = x) :
  forall e : V -> V,
  (forall x y, e (add x y) = add (e x) (e y)) ->
  (forall x y, e (sub x y) = sub (e x) (e y)) ->
  (forall x, e (e x) = e x) ->
  (forall v, ((e (sub v (e v)) = z /\ e (e v) = e v) /\ add (sub v (e v)) (e v) = v)) /\
  (forall k w, e k = z -> e w = w ->
    (sub (add k w) (e (add k w)) = k /\ e (add k w) = w)).
Proof. exact (WireSplit.interpreted types ops (conj a (conj b (conj c (conj d I))))). Qed.
End Additive.
End Split.
Print Assumptions Split.inverse.
