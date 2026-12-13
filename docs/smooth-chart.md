# Geometry in the smooth model

[Milestone G2](../MILESTONES.md#g2) · [The model, KL and finite fans](smooth-model.md) · [Axiomatic geometry](geometry.md) · [Source balance](bianchi.md)

The four-dimensional smooth model admits a frame in which every perfect metric field has a metric pairing, a Levi-Civita connection, a curvature tensor and both traces. The source balance holds for every solution in that frame. There is also an explicit flat Lorentzian solution. These statements have different quantifiers. In particular the existence of geometry for every perfect metric does **not** give a solution for every prescribed source.

The object-language result here concerns a coordinate space $V=R^J$. It neither assumes a global frame on an arbitrary manifold nor constructs one. [G3](classical-solutions.md) compares the geometry on open patches and overlapping smooth charts.

## How the interpretation works

Use the [smooth sheaf model](smooth-model.md) with line $R$, infinitesimal subobject $D$ and the sheaf $J$ of locally constant labels in $\mathrm{Fin}(4)$. [Labels](../gravity/Labels.lean) constructs $J$ by completion. For every sheaf $Y$, `coords` and `assemble` identify a section of $Y^J$ with four sections of $Y$, naturally in the stage. The proof uses local constancy. A label can vary between different opens of a disconnected plot.

[Four.valid](../gravity/Four.lean) supplies four labels, the internal disjunction that they exhaust $J$, and the sixteen entries of the Kronecker basis. It proves the antecedent read from the [actual formula](../gravity/FourSyntax.lean). The [Four derivation](../developments/four.py) proves that adding the four entries in two pairs gives a linear sum $s$ with interchange of sums, evaluation against each standard basis vector and the reconstruction law. This is the `system(s,e)` used below.

For a perfect symmetric matrix field $g$, the [realization](../developments/realization.py) produces a pairing $B$, a connection field $F$, a measured curvature field $C$, Ricci $A$ and scalar $z$. Each step has its own uniqueness statement relative to the preceding data. The connection law asserts bilinearity, absence of torsion and preservation of the metric by first-order transport. [The trace-field proofs](../developments/sections.py) pass from uniquely specified coefficients to actual maps.

The [source theorem](../developments/metric_source.py) takes the Einstein equation
$$
 A_x(v,w)+(\Lambda_x-\tfrac12z_x)B_x(v,w)=\kappa_x S_x(v,w)
$$
as a hypothesis over the chart. It constructs the dual frame, the covariant first-order coefficient of $S$ and the first-order coefficient of $\kappa$. The variable-coupling identity keeps the term involving the derivative of $\kappa$. The vanishing divergence conclusion assumes stationarity of both scalar fields at the point under consideration and cancellation by $\kappa_x$. Here stationarity means equality at $x$ and $x+dk$ for every direction $k$ and every $d:D$. Cancellation means $\kappa_x r=0\Rightarrow r=0$.

[Spacetime](../developments/spacetime.py) links these results. After [specialization](../gravity/SpacetimeSyntax.lean), `perfect_chart` has the following order of quantification.

1. There are $s,e$ satisfying the frame laws.
2. For **each** perfect $g$ there exist $B,F,C,A,z$ satisfying the geometric laws.
3. For **all** fields satisfying those laws and the equation, and every base point, the response identity holds. The conservation conclusion has the additional hypotheses above.

## A nonvacuous test

The [Lorentz proof](../developments/lorentz.py) reflects the zeroth direction of the standard form. It proves invertibility and the Lorentz frame equations, including reconstruction, in the internal language. The [vacuum proof](../developments/vacuum.py) extends this metric constantly over $V$. It uses zero connection, curvature, Ricci, scalar and source, with $\Lambda=0$ and $\kappa=1$. It verifies the geometric laws, equation, stationarity and cancellation. `flat_vacuum` in the smooth model discharges the finite-frame premise of this concrete existential. The flat example and the general frame theorem use separate existential witnesses.

## Assumptions and trust

The largest linked plans use eight commutative ring laws, square-zero and coverage by $D$, the KL isomorphism, a half with $h+h=1$, and three unique-description instances. These choose the value of a **total functional** relation of types $R^D\to R$, $V\to(V\to V\to V)$ and $V\to R$. [Description](../metatheory/Description.lean) proves the principle categorically. No choice of an element of an arbitrary inhabited object is a rule of the object language. [Koszul](../gravity/Koszul.lean) and [Scalar](../gravity/Scalar.lean) supply the operations and laws. The flat proof needs just the eight ring laws before the finite-frame premise is discharged. The [finite-fan results](smooth-model.md#finite-fans-on-smooth-manifolds) address the separate tangent axioms on smooth manifolds.

Lean checks the linked witnesses, their literal TPW/1 bytes and the proofs of their input laws. The host uses Lean 4.37.0-rc1 and the mathlib revision in `lake-manifest.json`. The audit permits `propext`, `Classical.choice` and `Quot.sound`. These are assumptions of the host proofs. Object-language classical logic is not among the inputs. The mixed-coefficient countertest in [Quantification](../gravity/Quantification.lean) would fail under a semantics that tested only the original stage.

## Reproduction

Use a clean source tree at each revision and run `lake exe cache get`. With CPython 3.13.5, run `python3 -I -S -B gravity/geometry.py` followed by the arguments in the table. The packet and byte counts are for complete linked plans before any cross-plan sharing. Each successful run reports `TOPOSPROOF AUDIT PASS`, rejects both an injected axiom and an unsafe definition in temporary fixtures and prints `PASS` for each target.

| Source | Arguments | Packets | TPW/1 bytes | Targets |
|---|---|---:|---:|---:|
| [563dc0e](https://github.com/hora-algebra/ToposProof/tree/563dc0ef248136550611fbdd814874c0dcd7186a) | `Four Lorentz Sections Realization --packed --share --module-bytes 32000 --jobs 1` | 39 + 66 + 42 + 233 | 117,283 + 300,978 + 302,515 + 1,509,590 | 24 |
| [3896b8a](https://github.com/hora-algebra/ToposProof/tree/3896b8ae3e3678334381050edca55522f81d5f5f) | `Vacuum --packed --module-bytes 32000 --jobs 1` | 88 | 425,473 | 9 |
| [8f3ae09](https://github.com/hora-algebra/ToposProof/tree/8f3ae09e4e5ccd23251049338ec343c4df83087e) | `MetricSource --packed --module-bytes 32000 --jobs 1` | 389 | 3,214,360 | 8 |
| [9153d16](https://github.com/hora-algebra/ToposProof/tree/9153d16b3f40afd53e4d66b3e8d10e5d008a034c) | `Spacetime --packed --module-bytes 32000 --jobs 1` | 416 | 3,333,848 | 3 |

The first run reused 38, 3 and 55 identical packets from preceding plans. The linker checks the expected statement and bytes again on reuse. No previous build is required. The last two runs used no cross-plan sharing. The final run's audited source closure had 187 modules, 5,394 declarations and 1,775 public theorems. The generated proofs are checked separately. Its three targets are `every_perfect_metric`, `chart_from_four` and `perfect_chart`.
