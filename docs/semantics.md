# What the Lean soundness theorem says

P4 · [First two tests](../MILESTONES.md#p4) at
[19e21ab](https://github.com/hora-algebra/ToposProof/tree/19e21ab1f9002dbc43946aae7700114519832bc0).
Run `python3 -B metatheory/check.py` with Lean 4.37.0-rc1 on PATH.
The build uses Init and a fresh temporary directory, rejects warnings and
prints axiom reports. No mathlib download is needed.

## Parameters of the theorem

[Category.lean](../metatheory/Category.lean) packages a category with chosen
terminal object, binary products, equalizers and exponentials, and an arrow
$1\to\Omega$. The class `Base.Topos` requires a unique classifier for every
mono. Explicitly, a map $p:X\to\Omega$ classifies $m:S\hookrightarrow X$
when for every $s:U\to X$, $ps$ is true precisely when $s$ factors through
$m$. The factor is unique by monicity. This is the universal property of
the pullback of truth. Testing all $U$ matters.

These are data for an elementary topos, with no NNO, booleanity, enough
points or preferred site. The interface is independent of mathlib. Giving
a category under a different interface requires a translation of its structure.

## Interpretation and substitution · 4/4

[Semantics.lean](../metatheory/Semantics.lean) assigns an object to each
atomic sort, interprets contexts as products and gives terms as arrows.
A variable environment at a stage $U$ is a tuple of arrows from $U$,
equivalently an arrow into the context product (`Env.taut_tuple`,
`tuple_taut`, `Env.tuple_pull`). Term evaluation commutes with every
change of stage (`reindex`). The theorem `denote_sub` identifies the denotation
of simultaneous substitution with composition of arrows. The identity
and composition laws are `substitution_id` and `substitution_comp`.
A signature is represented by a context of operation types and hypotheses
for the axioms. [TheoryModel](../metatheory/Sequent.lean) supplies operation
values at the terminal stage and requires the axioms to hold there.
A proof with free parameters can instead be interpreted at any stage.

## Logical rules and local existence · 4/4

[Logic.lean](../metatheory/Logic.lean) constructs connectives. Equality
classifies an equalizer. Implication is the equality of $p\wedge q$ with
$p$. Universal quantification compares the transpose of a predicate with
the constantly true function. Disjunction and existence use internal least
upper bounds. For example

$$
\exists a.\,P(a)\quad:=\quad
\forall r:\Omega.\ ((\forall a.\,P(a)\Rightarrow r)\Rightarrow r).
$$

[Existence.lean](../metatheory/Existence.lean) proves both quantifier
adjunctions and their reindexing laws. The theorem `hold_exists` proves that
an existential over $X$ is true exactly when there is an epimorphism
$U\to X$ and a witness at $U$. For the forward implication the projection
from the classified subobject is itself such an epi. Conversely, the witness
proves the pulled-back existential and the epimorphism reflects truth.

[Actions.lean](../metatheory/Actions.lean) constructs the elementary topos of
small left actions of a group, including the conjugation exponential and the
subobject classifier. In [LocalWitness.lean](../metatheory/LocalWitness.lean)
the regular action of the integers interprets an atomic type. The Lean
theorem `local_not_global` simultaneously proves the truth of the interpreted
formula $\exists x.\top$ and the absence of a global element, since translation
by one has no fixed point.

[Deduction.lean](../metatheory/Deduction.lean) gives typed proof trees for
each of the 23 pure rules, splitting projection into its two cases.
[Deriv.sound](../metatheory/Soundness.lean) proves soundness by induction.
[Deriv.inclusion](../metatheory/Sequent.lean) states the result as an actual
factorization of the subobject for the premises through that for the conclusion.
`Deriv.in_model` specializes to a supplied interpretation of the operations
and axioms. An indexed tree is the input to these statements. The relationship
between serialized data and a typed tree needs its own check.

## Trust and assumptions

In the pinned build, the audit for general substitution, soundness, inclusion
and interpretation reports Lean's propext and Quot.sound. The group action
construction additionally uses Classical.choice to extract a function from
the proof of pointwise unique factorization. This does not add a choice
rule to the interpreted logic. The axioms of each user theory are separately
reported by [the theory checker](theory.md). No Python result is used as
an axiom of the Lean theorem.
