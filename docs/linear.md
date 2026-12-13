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
