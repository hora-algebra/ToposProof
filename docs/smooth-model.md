# The smooth interpretation of ToposProof

[G1 derivations](axiomatic-sdg.md) · [G2 acceptance tests](../MILESTONES.md#g2) · [The site](sheaf.md) · [General soundness](semantics.md)

In a smooth model there can be a nonzero scalar $b$ at a stage where **every square-zero element of that stage annihilates it**. Why can the checker still validate the cancellation theorem
$$
\forall b:R.\;(\forall d:D.\;\iota(d)b=0)\Rightarrow b=0\;?
$$
The inner universal quantifier also tests every change of stage. We can check this on the exact formula decoded from the proof.

## From sheaves to a model of the syntax

[Sheaves](../gravity/Sheaves.lean) packages the sheaves of [the formal site](sheaf.md) in the size range `Space.{1}` into a category `E` with a terminal object, products and exponentials. [Classifier](../gravity/Classifier.lean) constructs a classifier using closed cosieves and supplies the elementary topos structure required by the general soundness theorem. This gives a particular instance of the same interface as in the [representation examples](representations.md).

[Forcing](../gravity/Forcing.lean) and [Local](../gravity/Local.lean) identify the abstract interpretations with Kripke–Joyal semantics. At a generalized element $x$ of stage $A$,

- equality is equality of sections, and a conjunction requires both assertions,
- implication tests all restrictions of $x$, and universal quantification tests all sections over those restrictions,
- disjunction holds when the restrictions on which one side holds form a cover,
- existential quantification holds exactly when the arrows over which some witness exists form a cover.

In particular the existential clause supplies no uniform choice of witnesses. The proof uses the local closure of the witness predicate. A theorem valid with a chosen global witness gives a sufficient special case.

[Line](../gravity/Line.lean) proves `nondegenerate` from distinct zero and unit sections. The line $R$ is the sheaf of compatible scalar samples. The map $\iota:D\hookrightarrow R$ is monic and `square_subobject` gives its precise factorization property. The map
$$
R\times R\longrightarrow R^D,\qquad (a,b)\longmapsto (d\mapsto a+\iota(d)b)
$$
has the coefficient map as its two-sided inverse. For **any sheaf of parameters** $X$ and arrow $f:X\to R^D$, `kl_in_context` gives a unique $X\to R\times R$ mapping to $f$.

## Matching the actual axioms

[ScalarSyntax](../gravity/ScalarSyntax.lean) encodes the two sorts, six operations and twelve formulas of [the standalone theory](../developments/sdg.py). [The tests](../test_gravity.py) compare the file byte for byte with the output of [the generator](../gravity/signature.py). [Scalar](../gravity/Scalar.lean) interprets the operations and proves `all_valid`. The assumptions at the object level are eight ring laws, monicity, square-zero, coverage of all square-zero scalars, and KL. No object-language excluded middle, choice or natural numbers object is needed.

The model refutes $\forall x:R.\; x=0\lor\neg(x=0)$. [Excluded](../gravity/Excluded.lean) pulls the interpreted formula back to the generic scalar and uses the formal site counterexample. By soundness, `no_decision_proof` rules out a typed derivation of this sentence from all twelve axioms. This is a metatheorem about the specified calculus and theory.

## The mixed coefficient test

[Mixed](../gravity/Mixed.lean) starts with a singleton smooth domain whose algebra is isomorphic to $\mathbb R$. Put $A=\mathbb R[\varepsilon]/(\varepsilon^2)$ and $b=\varepsilon$. Every square-zero element of $A$ has zero constant term. Thus each one kills $b$, although $b\ne0$. Now pass to $A[\eta]/(\eta^2)$. The $\eta$ coefficient of $\eta b$ is $\varepsilon$, so $\eta b\ne0$.

[Quantification](../gravity/Quantification.lean) identifies the tested premise inside `ReplayKL.statement.goal` by definitional equality. The theorem `all_extensions` computes its interpretation, including the change of stage. The theorem `regression` proves jointly that the single-stage test would accept the premise, that $b\ne0$, and that the actual interpreted premise fails. [Scalar.cancel](../gravity/Scalar.lean) applies the checked [cancellation certificate](../certificates/kl.tpw) to arbitrary arrows in this very model.

## Reproduction

The [model and regression](https://github.com/hora-algebra/ToposProof/tree/f2becd54fe6e54232e7215a913058c99e46abded/gravity) and [four-packet replay](https://github.com/hora-algebra/ToposProof/tree/86b0c2aaf4fefabee509297240fd00fb2090ed1a/gravity) use Lean 4.37.0-rc1 and the pinned Lake manifest. From revision `86b0c2aaf4fefabee509297240fd00fb2090ed1a`, with elan, Git and Python 3.11+ available, run

```sh
lean --version
lake exe cache get
python3 -B -m unittest -q
python3 -I -S -B gravity/replay.py
```

The last command includes a fresh [dependency build and audit](../verify_lean.py). To run only that part use `python3 -I -S -B verify_lean.py gravity metatheory`. The checks compare dependency revisions and the imported GR sources with the [previous hashes](../verification.txt). The [audit](../TrackAudit.lean) visits all project declarations in the imported modules, including private and generated ones. It rejects new axioms and unsafe code, with a narrow exception for Lean's registered constructor tag readers with the expected body and type. Both negative controls add an unused declaration, one an axiom and the other an unsafe definition. Both must fail.

| Conclusion interpreted in the smooth model | TPW/1 bytes | Sufficient object assumptions from the checked proof |
|---|---:|---|
| `KL_cancel` | 2,232 | KL and four ring laws |
| `derivative_exists` | 2,793 | KL, square-zero coverage and six ring laws |
| `derivative_unique` | 1,180 | KL |
| `product_rule` | 8,498 | Square-zero and seven ring laws, given the two derivative expansions |

[Replay](../gravity/replay.py) checks each [packet digest](../gravity/packets.sha256), generates a typed proof, checks erasure against the bytes, discharges the precise premise list and proves `Holds` for the decoded goal in this model. A host-side audit of the generated conclusion is required. Lean and its compiled dependencies remain trusted. The host uses `propext`, `Quot.sound` and `Classical.choice`. These are separate from the assumptions on the internal line.

At that revision 53 Python tests passed under CPython 3.13.5. The clean audit reported 158 project modules, 4,701 declarations, 1,560 public theorems and eight compiler tag readers. The first clean replay exposed a missing dependency on the erasure theorem. The replay now includes the metatheory in its build and a test checks that the generated imports are present.

This verifies the line and KL test in [G2](../MILESTONES.md#g2). The [four-dimensional replay](smooth-chart.md) covers the frame, geometry and field balance. The next section proves infinitesimal gluing. Comparison with classical Einstein solutions belongs to G3.

## Finite fans on smooth manifolds

At [267f98a](https://github.com/hora-algebra/ToposProof/tree/267f98af3b5f3f23ab297f2b1244da8e5c02ac21/gravity) the same commands also exercise the tangent theory. The raw space $X$ can be any space preserving the required fan diagrams. The main application is the atlas construction of a smooth manifold without boundary. Write $Y$ for its associated sheaf. For a finite set $K$, define
$$
D(K)=\{(d_i)_{i\in K}\in R^K\mid d_i d_j=0\text{ for all }i,j\}.
$$
This is one first-order block. The vanishing equations apply **within** that block. They would be false for the two generators in the mixed coefficient test.

The [disk](../gravity/Disk.lean) is a sheaf by coordinatewise gluing and local equality on the line. [DiskPaths](../gravity/DiskPaths.lean) identifies maps out of this disk with samples on prolonged tests, using evaluation at the universal tuple. Prolongation preserves local isomorphisms because the restrictions of a prolonged test still run over the same parameter opens. [Rays](../gravity/Rays.lean) checks that the algebra projections recover the actual restrictions to the infinitesimal axes.

The result of [Microlinear](../gravity/Microlinear.lean) is a natural isomorphism
$$
Y^{D(K)}\;\cong\;
\{(p,(v_i))\in Y\times (Y^D)^K\mid v_i(0)=p\text{ for every }i\}.
$$
For nonempty $K$ the paths determine the base point too. The original limit property comes from [glued_fan](../GR/GluedLimits.lean). The proof passes through sheafification and identifies the legs of the comparison map. This argument covers all finite fans. More general infinitesimal limits require their own argument.

[FanMaps](../gravity/FanMaps.lean) supplies the actual coordinate maps. [TangentModel](../gravity/TangentModel.lean), [Tangential](../gravity/Tangential.lean) and [Glue](../gravity/Glue.lean) interpret the [generated formulas](../gravity/TangentSyntax.lean) for five sorts and 27 symbols. [Tangent.manifold](../gravity/Tangent.lean) proves all 58 axioms in the smooth interpretation. In this signature, the base manifold and its model vector space are small types, and the sheaf objects have values in `Type 1`.

The 13 additional packets prove existence and uniqueness of the sum, the base, symmetry, unit, inverse and associativity laws for addition, and six scalar action laws. The `sum_exists` packet uses only `glue2` and `sum_unique` uses only `separate2`. The 18,537-byte `sum_assoc` packet uses `glue3` and `separate2` along with coordinate equations. The corresponding hypothesis list begins with the four already given addition graphs. It does not require `glue2` to supply further witnesses. None of the 13 derivations uses KL.

At this revision 55 Python tests passed. The clean build included 178 project modules, 5,273 declarations and 1,750 public theorems, with eight compiler tag readers and both negative controls rejected. All 17 packets produced audited smooth-model theorems. The host assumptions are the same as above. To check just the longest packet after the clean build, run `python3 -I -S -B gravity/replay.py sum_assoc`. This command rebuilds the model as well.
