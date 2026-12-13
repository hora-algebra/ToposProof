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
