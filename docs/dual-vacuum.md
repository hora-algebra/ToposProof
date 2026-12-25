# Two vacuum solutions over the infinitesimal disk

[G5](../NEXT.md#g5) · [Causal conditions](causal-conditions.md) · [Smooth model](smooth-model.md)

Two families of solutions can agree at every ordinary parameter and still give different maps into the object of solutions. On the flat chart the two families below are also isometric. This example separates three questions about equality, ordinary points and gauge.

## A · Constant fields on spacetime

Let $V=R^4$ with the standard axes and finite sum. Fix the vacuum data $\Lambda=0$, $\kappa=1$, $S=0$. Given a perfect Lorentz matrix $g$ and a timelike vector $u$, make both constant in the **spacetime** variable. The metric pairing is the one represented by $g$. The connection coefficients, measured curvature, Ricci tensor and scalar curvature are all zero.

The [internal proof](../developments/flat_family.py) proves the full conjunction with these witnesses. It uses the eight commutative ring laws in the linked plan. The proof supplies the independent coordinate system theorem as well. The metric and observer hypotheses remain visible. [Projection reduction](../metatheory/Projections.lean) and [FlatSolution](../gravity/FlatSolution.lean) connect the formula about separate functions to the existential in [the chart problem](../gravity/ChartProblem.lean). [Flat.solves](../comparison/Flat.lean) uses the actual smooth interpretation.

## B · A nonconstant parameter

Write $D=\{d\in R\mid d^2=0\}$ and $\eta=\operatorname{diag}(-1,1,1,1)$. In the smooth sheaf model, for **every** sheaf $X$ and arrow $d:X\to D$, take

$$
g_d=(1+d)\eta,\qquad g_d^{-1}=(1-d)\eta,\qquad u_d=(1-d/2)e_0.
$$

[The frame and observer proof](../comparison/Dilation.lean) uses $(1+d)(1-d/2)^2=1$. The observer has norm $-1$. The [solution arrow](../comparison/DualVacuum.lean) lies over the vacuum data and restricts along every map of parameter sheaves.

Take $z$ at the identity of $D$ and $w$ at the zero endomorphism. The map $z:D\to\mathrm{Sol}$ is monic since one can recover $d$ from the $11$ component of the metric by subtracting one. The map $w$ factors through the terminal sheaf. Every $p:1\to D$ is zero, hence $z p = w p$. At the universal dual-number test, [firstCoeff](../comparison/DiskPoints.lean) extracts the coefficient of the generator from that same component. The answers are $1$ for $z$ and $0$ for $w$. Thus the two metric fields differ and so do the two solutions. This computation uses a stage of the site and does not assume enough ordinary points.

## C · The coordinate change

[The relative isometry](../comparison/DilationGauge.lean) from the constant solution to the varying one is

$$
(t,x)\longmapsto(t,(1-d(t)/2)x).
$$

Its inverse has factor $1+d(t)/2$. The proof calculates the differential along spacetime, checks the metric and the observer, and quantifies over arbitrary changes of parameter. On the reduction the change is the identity. The example gives a variation along a gauge orbit. It does not establish any physical moduli, nonzero curvature or a classification of linearized solutions. [The linearized equation](smooth-families.md#c--first-variations) characterizes all first variations on this chart.

## Reproduction

Use [9361d50](https://github.com/hora-algebra/ToposProof/commit/9361d5050f063d7a0619409168eaf39f5c267efc), CPython 3.13.5, Lean 4.37.0-rc1 and the pinned mathlib.

```sh
lake exe cache get
python3 -I -S -B gravity/flat_replay.py --jobs 1
python3 -B -m unittest -v test_flat_family
```

The clean run used the `FlatFamily` stage of `gravity/family_replay.py --with-flat --jobs 1` followed by `flat_replay.apply_checked` on the very same build directory. The standalone command above performs these steps together. The separate auxiliary uniqueness run was superseded after this stage.

* The source audit covered 344 modules, 9,641 declarations and 2,915 public theorems. The added axiom and unsafe declaration probes failed as required. Lean's allowed host axioms are `propext`, `Classical.choice` and `Quot.sound`.
* The 64 packets contain 489,194 TPW/1 bytes. Plan digest `ba7a4f4221c7e8e6f0ba1a9ecf9f16cb3307885a4785bb5444a2bb14cad1acd8`.
* `coordinate_system` and `observed_vacuum` passed. The [application](../gravity/flat_replay.py) checked `chart_law`, `flat_law`, `family`, `vacua` and `isometric_vacua`.
* [Tests](../test_flat_family.py) compare the exact conclusion with and without the observer hypothesis and reject a substituted target or an added theory assumption.
