# User theories in ToposProof

A theory declares object symbols, typed operations and closed axioms over
the operations. A theorem may refer to these axioms and to earlier theorems.
A theory interpretation supplies a type for every sort, a term of the
translated type for every operation and a proof for **every** axiom.
This is syntactic interpretation between theories. Semantic soundness in an
elementary topos is a separate [milestone](../MILESTONES.md#p4).

## An idempotent from a retraction

Start with [an endomorphism](../examples/theories/idempotent.json) satisfying
$e(e(x))=e(x)$. The [image proof](../examples/theories/image.json) derives

$$
\forall y.\ (\exists x.\ e(x)=y)=(e(y)=y)
$$

as an equality in Ω. Now take [two maps](../examples/theories/retraction.json)
$i:B\to A$ and $r:A\to B$ with $r i=1_B$. Interpret $V$ as $A$ and $e$ as
$\lambda a.\ i(r(a))$. The [assignment](../examples/theories/split.json)
includes a derivation using beta reduction and equality transport

$$
e(e(x))=i(r(e(x)))=i(r(i(r(x))))=i(r(x))=e(x).
$$

Run from the repository root with Python 3.11 or later.

```sh
d=examples/theories
python3 -I -S -B theory.py compile "$d/idempotent.json" "$d/image.json" > image.cert
python3 -I -S -B theory.py check "$d/idempotent.json" image.cert
python3 -I -S -B theory.py interpret "$d/idempotent.json" "$d/retraction.json" "$d/split.json" --certificate image.cert > split.cert
python3 -I -S -B theory.py check "$d/retraction.json" split.cert
python3 -I -S -B theory.py core "$d/retraction.json" split.cert > split.core
python3 -I -S -B toposproof.py check split.core
```

The first proof uses **idem**. After translation, **image_image_fixed** uses
**image_idem**, whose only axiom dependency is **ri**. The last command
accepts a closed theorem universally quantified over $r,i$ with the
retraction law as premise. Inspect the printed conclusion to check that it
matches the intended theorem. Use interpret without a certificate to check
just the assignment and list dependencies of all its proofs.

## File and scoping rules

Use the [core syntax](core.md). A theory file has exactly these keys.

| Key | Value |
|---|---|
| sorts | List of distinct atom names |
| operations | Object mapping operation names to types over these atoms |
| axioms | Object mapping statement names to formulas of type Prop |

Operation names are the available free term variables. Functions are
curried by using `arr` and `app`. A bound variable shadows an operation
with the same name. There are separate namespaces for sorts, operations and
statements. Identifiers are ASCII as in the core. Duplicate JSON keys are
errors. No declaration is added to the pure kernel.

A book has one key `theorems`, a nonempty ordered list of objects with
`name`, `goal` and `proof`. The proof constructor `["use",name]` imports a
declared axiom or a prior theorem. Names must be unique. A numerical hyp
may only access hypotheses introduced **inside this proof**. The compiler
checks the entire book and exports the last theorem or the one selected
by `--target NAME`, with just its reachable earlier lemmas.

A map has three keys. `sorts` assigns source names to target types,
`operations` assigns source names to target terms, and `proofs` assigns
source axiom names to proofs checked in the target. The checker validates
the full map, including axioms unused by the theorem. Translated statements
use the prefix `image_` with extra leading underscores if needed to avoid
a target axiom. Translation substitutes types and simultaneously substitutes
operation images, lifting them under binders in terms and proof annotations.
It rechecks the result. The resulting certificate stands on its own in the
target theory. To verify its relationship to a specific input, rerun the map.

## Theory-1 certificates

The four keys are `format` (exactly `ToposProof/Theory-1`), `signature`
(sorted sorts and the entire operation map), `assumptions` (the exact
transitive axiom map), and `theorems` (ordered, reachable rows with the
goal and proof in indexed syntax). Free index zero at the root denotes
the first operation in lexicographic order. Local binders push operations
outwards. Axioms remain external inputs to verification. A certificate
cannot approve its own missing or altered axiom.

Replay recomputes all dependency edges, checks the manifest and constructs
one ToposProof/1 derivation. Named axiom references become local hypotheses.
Each lemma L is cut into the remaining proof of G via proofs of L ⇒ G and L.
All axioms used become explicit antecedents and all operations become
universally bound. The unmodified pure checker validates this derivation.
The report lists sufficient syntactic dependencies, including any that could
be removed by finding a shorter proof. It does not establish necessity or
consistency of the chosen axioms.

The optional [authoring helpers](../prooflib.py) generate ordinary source.
They do not enter replay. Checking a named claim relies on the theory reader,
translation and dependency logic in [theory.py](../theory.py) as well as
the core. Only the core is needed to check the exported closed formula.
See [the tests](../test_theory.py) for negative cases.
