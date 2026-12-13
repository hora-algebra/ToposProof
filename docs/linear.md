# Internal linear algebra

## Splitting an idempotent

R1, first test · 4 points at [cfcbc67](https://github.com/hora-algebra/ToposProof/tree/cfcbc6778de9f43f91aa4cd0935792a3b3e6c252).

[The theory](../developments/linear.py) has two sorts $R,V$.
$R$ is a [commutative ring with unit](../developments/ring.py). For a
**discrete field** we additionally require
$0=1\Rightarrow\bot$ and
$\forall a.\ a=0\lor\exists b.\ ab=1$.
This internal disjunction can be local. The theory has no axiom deciding
all propositions. It puts no restriction on characteristic.
$V$ is an abelian group with subtraction defined by $x-y=x+(-y)$.
Its left scalar action is unital, associative and additive in each argument.
Linearity means preservation of addition and scaling.

Subspaces are predicates closed under zero, sums and scaling. For any
linear endomorphism $e$, the checked statements `kernel_closed` and
`image_closed` apply to

$$K(k)\equiv ek=0,\qquad I(w)\equiv\exists u.\ eu=w.$$

The second statement eliminates the local preimages in the scope of
the existential rules. If $e^2=e$, `image_fixed` identifies $I(w)$ with
$ew=w$. The two linear maps in `decomposition` are

$$v\longmapsto(v-ev,ev),\qquad(k,w)\longmapsto k+w.$$

The conclusion contains closure of both predicates, linearity of the
residual and the two identities for linearity of addition on the product,
membership of the components, and **both inverse laws**. The input
includes linearity of $e$. The core expresses the restricted product by
predicates and hypotheses on the two components. There is no basis,
finite dimension, or selection of preimages.

### Evidence

At the pinned commit, run with Python 3.13.5 and the [host versions](release.md).

```sh
d=$(mktemp -d)
python3 -B -m developments.linear theory > "$d/field"
python3 -B -m developments.linear module > "$d/module"
python3 -B -m developments.linear book > "$d/book"
python3 -I -S -B theory.py compile "$d/field" "$d/book" > "$d/proof"
python3 -I -S -B theory.py check "$d/module" "$d/proof"
python3 -B -m unittest -v
python3 -B metatheory/check.py
python3 -B hosts/check.py agda
python3 -B hosts/check.py rocq
```

The full book has 19 derivations. The named dependencies of
`decomposition` are exactly `scale_sum`, `v_assoc`, `v_comm`, `v_neg`,
`v_sub`, `v_zero`. [Tests](../test_linear.py) check the exact goal and
replay with just these six axioms. Removing any one rejects this proof.
This is a dependency report, with no claim that other proofs need them all.
Replacing idempotence with truth also rejects the additive derivation.
All 34 Python tests passed.

The [additive subproof](../developments/splitting.py) is identical in the
full book and the compact [TPW/1 packet](../certificates/split.tpw)
(1,237 bytes, SHA-256
`06df37ecac2f1336294948f418867d8b8852044d80fd9efc57a9337f59b21275`).
Its four premises are $0+x=x$, $x-x=0$, $(x-y)+y=x$ and $(x+y)-y=x$.
It quantifies over endomorphisms preserving addition and subtraction
and satisfying idempotence. In the full book the four laws and preservation
of subtraction are proved from the group structure and additivity.

[Lean](../metatheory/ReplaySplit.lean), [Agda](../hosts/agda/Examples.agda)
and [Rocq](../hosts/rocq/Examples.v) recheck this packet. Lean reports
`propext`, `Classical.choice` and `Quot.sound`. Agda typechecks
`Split.inverse` in safe mode without K. Rocq reports `Split.inverse`
closed under the global context. The full higher-order book is checked
by ToposProof. The three-host comparison here covers the additive inverse
laws with fixed points. A model must still supply its operations and laws.

## Retractions and complements

R1, second test · 3 points at
[1fb4173](https://github.com/hora-algebra/ToposProof/tree/1fb4173637f57534d2d8528b74d95f064c1356d1).

For any internal subspace $P:V\to\Omega$, the
[complement proof](../developments/complement.py) gives

$$
(\exists f:V\to V.\ \operatorname{Ret}(P,f))
\quad =_\Omega\quad
(\exists Q:V\to\Omega.\ \operatorname{Direct}(P,Q)).
$$

Here $f$ is linear, lands in $P$ and fixes every member of $P$.
The right side requires that $Q$ be a subspace and **every** $x$
have a unique ordered pair $u\in P$, $w\in Q$ with $u+w=x$.
The proof quantifies over $P$ internally. The equality holds after
arbitrary changes of parameter stage.

* From $f$ use $Q=\ker f$. Applying $f$ to a proposed decomposition
  recovers its first component. Cancellation recovers the second.
* From $Q$ form the relation $R(x,u)\equiv\exists w.\ P(u)\land Q(w)\land u+w=x$.
  Totality and single-valuedness are proved before applying
  [unique description](wire.md#discharge-of-unique-description).
  The sum of two decompositions and a scalar multiple of a decomposition
  are again decompositions. Uniqueness therefore supplies linearity.
  This argument chooses no basis and supplies no general selection rule.

The object audit lists the six laws used by the splitting proof plus
`describe`. Deleting `describe` rejects this derivation and leaves
`kernel_complement`, `projection_functional`, `select_unique` and
`selected_retraction` valid. The Lean theorem `Complement.reduced` discharges
this extra premise by its proof in every elementary topos.
[Tests](../test_complement.py) also reject replacing the uniqueness
condition by truth. The equivalence of existential assertions alone
does not produce a global retraction from an internally inhabited
object of complements.

## A sharp test in rank one

R1, third test · 3 points at
[7198578](https://github.com/hora-algebra/ToposProof/tree/71985781e7e82f74b7d6ed1de19a80c3790db1f9).
[Scalar line proof](../developments/line.py) · [Tests](../test_line.py)

Take the discrete field above as a vector space over itself.
`basis_one` gives existence and uniqueness of the coefficient of $1$.
The [checked interpretation](../developments/line.py) sends $V$ to $R$,
scalar multiplication to multiplication, and subtraction to its ring
formula. It validates all the vector-space axioms and specializes
the previous retraction predicate exactly. Write $S$ for the assertion
that **every internal subspace** of this line admits a linear retraction.

$$ S\quad =_\Omega\quad (\forall t:\Omega.\ t\lor\neg t). $$

For an arbitrary truth value $t$, the predicate
$P_t(x)\equiv t\lor x=0$ is a subspace. Apply $S$ and evaluate the
retraction at $1$. Its membership proof gives $t$ or $f(1)=0$.
In the latter case $t$ would force $f(1)=1$, contradicting $0\ne1$.
This implication uses just `add_assoc`, `add_neg`, `add_zero`, `dist`
and `nontrivial`. It works even without the inverse axiom.

Conversely, decide $P(1)$ using excluded middle. If true, use the
identity. Otherwise, the field disjunction shows that any member of $P$
is zero, so the zero map works. This direction uses `add_assoc`,
`add_neg`, `add_zero`, `dist`, `field`, `mul_comm` and `mul_one`.
The two logical principles occur in the statement. Neither is an axiom.

A classical proof that splits by cases on whether a subspace is the
whole line needs justification even in ambient dimension one. We make
**no finite-generation assumption on the subspace**. This test leaves
open what follows for a *specified* finite free subspace with extra data.
An idempotent supplied as input avoids this obstruction entirely.

## Replaying the complete proofs in Lean

At 7198578 use CPython 3.13.5 and Lean 4.37.0-rc1, with no mathlib.
From the repository root run

```sh
python3 -B -m unittest -v
python3 -I -S -B metatheory/replay.py Corpus Decomposition Complement
python3 -I -S -B metatheory/replay.py ScalarLine
```

There are 45 Python tests at this revision. To inspect the three
object-level dependency reports independently, run

```sh
d=$(mktemp -d)
for name in linear complement line
do
  python3 -B -m "developments.$name" theory > "$d/theory"
  python3 -B -m "developments.$name" book > "$d/book"
  python3 -I -S -B theory.py compile "$d/theory" "$d/book" > "$d/cert"
  python3 -I -S -B theory.py check "$d/theory" "$d/cert"
done
```

| Full proof | TPW/1 octets | SHA-256 |
|---|---:|---|
| Decomposition | 15,758 | `e743d346181645b55959ce0f14abcbd0cb2aed454adbad86fad42761884f7067` |
| Complement | 31,151 | `f61a851c3052b036a7879c6a6bc34b5416f87414508b7b3d5559e62fe6e838bc` |
| ScalarLine | 5,273 | `103d1416cf3b2cb09e8c2b2a01d34e1baa67d607adc5302db2f624d96392d825` |

Each [replay](../metatheory/replay.py) regenerates the packet and checks
the hash, then Lean checks the [typed witness](wire.md#typed-witnesses-for-large-packets).
The Lean reports for `valid` and `reduced` allow `propext`,
`Classical.choice` and `Quot.sound`. Only the additive subproof of the
first theorem is part of the Agda and Rocq checks.
