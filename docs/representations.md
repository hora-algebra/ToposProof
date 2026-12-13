# Models of the internal linear-algebra proofs

R2, first test · 3 points at [d2b5235](https://github.com/hora-algebra/ToposProof/tree/d2b52352371b93b5569c4c4db2e95951b653afbb).
The [internal proofs](linear.md) are independent of any choice of model.

## What is instantiated

The same 1,237 octets in [split.tpw](../certificates/split.tpw)
give the two inverse laws. The [readback](../metatheory/Splitting.lean)
constructs a model from three operations and four identities, then applies
`ReplaySplit.interpreted` with an idempotent preserving addition and subtraction.
[Summands](../metatheory/Summands.lean) constructs the two equalizers, the
addition map and an inverse with specified projections. It uses
[image.tpw](../certificates/image.tpw) through `Idempotent.arrow_image`
to identify the fixed subobject with the local image. This works in
every elementary topos.

For any [small category](../metatheory/Presheaf.lean), coherent families
over incoming arrows form exponentials. [Sieves classify monos](../metatheory/Classifier.lean).
This supplies the required topos, including its quantifier semantics.
In [the three specializations](../representation/Models.lean) take
a field $K$, small sets of vectors and the following bases.

| Model | Restriction | Lean theorem |
|---|---|---|
| Sets presented by presheaves on the terminal category | Identity | `set_split` |
| Left $G$-sets presented by presheaves on $BG^{op}$ | $g$ acts by $\rho(g)$, for an ordinary mathlib representation | `group_split` |
| Presheaves on the path category of $Q$ | A generating edge $i\to j$ acts by $V_j\to V_i$ | `OppRep.path_split` |

In the group site, following $g$ by $h$ gives $gh$, so restriction
gives $\rho(gh)=\rho(g)\circ\rho(h)$. For quivers
`OppRep.Hom.path` proves naturality along every path from commutation
on generators. Both inverse arrows are natural transformations.
`Linear.Hom.natural_parts` spells out the two component equations.

## The constant field

The [signature](../representation/Signature.lean) is generated from all
19 axioms of [the Python theory](../developments/linear.py), in its actual
operation context. The model fixes the scalar object to the constant
presheaf on a field. Pointwise linearity gives the operations on
[vector presheaves](../representation/Linear.lean). The [interpretation](../representation/Interpretation.lean)
checks every formula, including the field disjunction by restriction to
representable stages. A scalar depending on parameters need not be
uniformly zero or uniformly invertible.

In the other direction, `Internal K C` consists of a presheaf, operations
and a proof of satisfaction of the 19 formulas. [Reconstruction](../representation/Internal.lean)
recovers vector-space structures and linear restriction maps.
`Internal.recover` verifies the original operations are recovered.
The small packet uses only the four additive identities. The full
theory check separately establishes what makes these models vector spaces.

## The one-arrow tests

* On $\mathbb C^2\xrightarrow{1}\mathbb C^2$ projection to the first
  coordinate at both ends splits by the common proof. See
  [plane_split](../representation/Parallel.lean).
* For $\mathbb C\xrightarrow{1}\mathbb C$ an endomorphism projecting
  onto $0\to\mathbb C$ would vanish at the source and be the identity
  at the target. Naturality at $1$ gives a contradiction.
* More strongly, in a path category with any edge, the sieve of
  positive-length paths into its target contains the edge and omits the
  identity. The [presheaf logic proof](../metatheory/PresheafLogic.lean)
  rules out validity of internal excluded middle. Interpreting the
  [rank-one equivalence](../certificates/line.tpw) yields
  [no_reducibility](../representation/LineFailure.lean) for any constant
  field. The ambient scalar line is finite free. The quantifier ranges
  over all subobjects. Failure of validity alone does not establish
  internal validity of the negated assertion.

## Reproduce

Use CPython 3.13.5, Lean 4.37.0-rc1 and the [pinned mathlib checkout](../lake-manifest.json).
With elan, Lake, Git and network access for the cache, run

```sh
lake exe cache get Mathlib.Basic.Complex.Basic Mathlib.LinearAlgebra.Prod \
  Mathlib.Algebra.Group.MinimalAxioms Mathlib.Algebra.Module.MinimalAxioms \
  Mathlib.CategoryTheory.PathCategory.Basic Mathlib.RepresentationTheory.Basic
python3 -B -m unittest -v
python3 -I -S -B representation/check.py
```

At d2b5235 the Python tests pass (48), and the [checker](../representation/check.py)
reports `PASS representation 8 modules`. It compares the generated signature,
checks dependency Git revisions and compiles the metatheory and representation
sources into a fresh directory. It trusts the installed binaries and
compiled mathlib dependencies. The printed Lean axiom reports use
`propext`, `Classical.choice`, `Quot.sound`. This interpretation in
Lean leaves the [object assumptions](linear.md) unchanged.

## A projection that exists internally

R2, second test · 4 points at [61b7993](https://github.com/hora-algebra/ToposProof/tree/61b7993b5e1bdb035ff1f5791c9f7e4a82d5df84).

Let $n\in\mathbb Z$ act on $V=\mathbb C^2$ by
$T_n(x,y)=(x+ny,y)$. Take $P$ to be the first axis. There are three
different witness questions.

| Question | Result | Lean evidence |
|---|---|---|
| Is there a complement as an ordinary complex vector space? | Yes. Take the second axis. | [underlying](../representation/ShearExact.lean) |
| Does the internal formula asserting a linear projection onto $P$ hold? | Yes, and the R1 proof then supplies internal existence of a direct complement. | [local_retraction and fromCriterion](../representation/ShearInternal.lean) and the replay below |
| Can we give a global point of that projection predicate, or an invariant complement? | Neither exists. | [internal_vs_global](../representation/ShearGlobal.lean) and [no_invariant](../representation/Shear.lean) |

Every underlying complement is uniquely the graph $x=ay$ of some
$a\in\mathbb C$. Its translate is $x=(a+n)y$. The
[object of actual complementary submodules](../representation/ShearExistence.lean)
therefore covers $1$, yet has no fixed point. Both a direct action topos
and the presheaf presentation validate the existential over this object.

To check the **original R1 formula**, use the regular action as a cover
of $1$. The family $p_n(x,y)=(x-ny,0)$ satisfies
$p_{m+n}(T_m v)=T_m(p_n v)$. Its transpose is a generalized element of
$V^V$ on that cover. The proof evaluates additivity, scalar multiplication,
landing in $P$ and fixing $P$ on this family. A global witness would
have to commute with $T_1$ and send $(0,1)$ to a fixed vector. Applying
additivity to $T_1(0,1)=(1,0)+(0,1)$ then gives $(1,0)=0$.

The [application generator](../representation/signature.py) extracts
the subformulas and checks the named premises. Lean matches the exact
[sequent](../representation/Criterion.lean) against the typed derivation
whose erasure is the pinned R1 certificate. The six additive and
distributive hypotheses follow from the interpreted theory. Unique
description is [valid in the topos](../metatheory/Description.lean).
The theorem uses no internal choice principle. The explicit object of
submodules and the existential formula are checked separately. We have
not identified their classifying objects by a formal isomorphism.

The associated short exact sequence has injection $x\mapsto(x,0)$ and
quotient $(x,y)\mapsto y$, both with trivial one-dimensional endpoint
representations. Lean checks injectivity, exactness and surjectivity,
an underlying section and retraction, and impossibility of equivariant
versions of either.

### Full reproduction at 61b7993

Use the versions and first cache command above, then run

```sh
lake exe cache get Mathlib.RepresentationTheory.Intertwining Mathlib.Algebra.Exact.Basic
python3 -B -m unittest -q
python3 -I -S -B representation/check.py --bridge
```

The Python suite passes 49 tests. The bridge prints the 31,151-byte
certificate hash recorded in [R1](linear.md), audits
`ToposProof.Representations.Shear.verifiedComplement` and reports
`PASS shear replay`. The same host axiom whitelist and mathlib trust
boundary apply as in the first test. Omitting the bridge flag checks the
model and conditional specialization without replaying this large proof.
