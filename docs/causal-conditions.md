# Which vectors are timelike?

[G4 and G5](../NEXT.md#general-relativity) · [The smooth solution correspondence](classical-solutions.md)

Let $B$ be the metric pairing on four-vectors. To test the sign of $x$ the proof language uses a ring formula

$$N(x) \equiv \exists t\,.\; t^2(-x)=1.$$

An observer is a field $v$ with $N(B(v,v))$. Two observers for the same metric have the same time orientation when $N(B(v,w))$. For instance, in the real Minkowski frame the test accepts the first basis vector, rejects a null vector and separates the first basis vector from its negative.

## A · The internal argument

The [frame predicate](../developments/metric.py) requires four vectors with the sixteen inner products of $\operatorname{diag}(-1,1,1,1)$ and a reconstruction identity for **every** vector. The metric predicate also requires symmetry and an inverse. The frame has an existential quantifier. In a topos this allows witnesses on a cover, with no requirement for local choices of frame to agree on overlaps.

[Two proofs](../developments/observer.py) give the following conclusions in the internal language.

* $N(x)$ holds precisely when $-x$ is the square of a unit. In the forward direction use $a=t(-x)$ and $b=t$ to obtain $ba=1$ and $a^2=-x$.
* A Lorentz frame gives an observer. The first vector has norm $-1$, so the sign test has witness $1$. Eliminating the frame and reintroducing the observer gives existential **local** existence.

The proofs use associativity and commutativity for addition and multiplication, the two identities and additive inverses. They use no order or choice axiom. Over a general ring the meaning of $N$ is the unit-square condition. The interpretation as a real inequality requires the smooth model. Even in that model a global observer is extra data in a solution.

## B · The smooth model

[Locality](../comparison/Locality.lean) identifies truth of an existential over a smooth open set with witnesses on a neighbourhood of each point, for an arbitrary witness sheaf. [Signature](../comparison/Signature.lean) reads all sixteen equations and reconstruction through the interpretation. [Frame algebra](../comparison/FrameAlgebra.lean) proves reconstruction from the square frame equations over commutative rings. Starting with a frame at one real point, [orthogonalization](../comparison/Orthogonal.lean) and [normalization](../comparison/Normalize.lean) produce a smooth frame nearby.

Consequently [`Lorentz.chart_signature`](../comparison/FrameDescent.lean) identifies the interpreted signature of a smooth matrix $g$ with the conjunction of a smooth metric inverse and ordinary pointwise Lorentz signature. In the other direction one can restrict the local witnesses and evaluate at real points.

For any parameter sheaf $X$ and scalar $f:X\to R$, [`Order.reductions`](../comparison/SignTest.lean) says $N(f)$ holds precisely when every real reduction of every plot is strictly negative. [Smooth functional calculus](../comparison/Positive.lean) supplies $1/\sqrt{-f}$ in this case. This particular formula has a global witness. `Order.local_observer` produces a vector only after pullback along an epimorphism.

## C · Global comparison

[`Causal.Solutions`](../comparison/Causal.lean) uses the interpreted signature on atlas charts, the sign formula on the chosen observer and the [G3 chart equations](classical-solutions.md). `correspondence` and `agrees` identify these solutions with smooth ones in both directions and recover the earlier plot map. `orientation_iff` identifies the quotient relation by equality of the metric and the cross sign test. `natural` and `oriented_natural` cover simultaneous pullback of the metric, observers and prescribed data by a spacetime diffeomorphism.

These are statements about global solutions on a fixed smooth four-manifold. The atlas, the quotient and the comparison are Lean constructions. No time orientability, existence of a solution for arbitrary data or global choice of frame is inferred.

## Reproduction

At [0faa442](https://github.com/hora-algebra/ToposProof/commit/0faa4423f55d2274472268425c60c1184cd59818), use Lean 4.37.0-rc1, the pinned mathlib and CPython 3.13.5.

```sh
lake exe cache get
python3 -I -S -B comparison/replay.py --jobs 1
python3 -B -m unittest -q
```

* The [observer plan](../comparison/time_laws.py) contains nine TPW/1 packets (6,756 bytes), digest `9dff1fd0a1c13c55809a9d58eb7fae333a2e122b1bb77d4d9b2df67f1e245d27`. [TimeLaws](../comparison/TimeLaws.lean) checks the linked proofs and their specializations.
* Clean replay audited 303 modules, 8,526 declarations and 2,520 public theorems. The host allows `propext`, `Classical.choice` and `Quot.sound`. Both the added axiom and unsafe declaration probes were rejected.
* All six [chart targets](classical-solutions.md#reproduction) and 17 [applications](../comparison/replay.py) passed, including `causal_solutions`, `causal_agrees`, `causal_covariance`, `orientations`, `orientation_law` and `oriented_covariance`.
* All 133 Python tests passed, including a [change of sign](../test_comparison.py) that the same observer proof must reject.
