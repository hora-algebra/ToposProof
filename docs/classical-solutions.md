# From an infinitesimal square to smooth solutions

[Milestone G3](../MILESTONES.md#g3) · [Axiomatic geometry](geometry.md) · [Smooth model](smooth-chart.md) · [Prior comparison](../GR/SheafCorrespondence.lean)

Fix a smooth four-manifold $M$ with its smooth atlas, scalar fields $\Lambda,\kappa$ and a covariant two-tensor $S$. The chart interpretation of ToposProof gives the same solutions, with a chosen observer, as the smooth equation
$$
 \mathrm{Ric}(g)+(\Lambda-\tfrac{1}{2}\mathrm{Scal}(g))g=\kappa S .
$$
Both the metric and the observer vary. Neither scalar field has to be constant or invertible. The equivalence commutes with diffeomorphisms when the three prescribed fields move with the metric. For a symmetry of one fixed problem the diffeomorphism must preserve the prescribed fields.

Lean uses `M : Type` with `TopologicalSpace M`, `ChartedSpace (Fin 4 → ℝ) M` and `IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ M`. The ordinary side uses the project's smooth atlas presentation `Ordinary M` with overlap laws. The comparison concerns smooth manifolds without boundary. There is no hypothesis of a global coordinate system or a global orthonormal frame.

## What gets compared

### One open set

On an arbitrary open $U\subseteq\mathbb R^4$, [display](../comparison/Derivative.lean) identifies smooth scalar functions with maps from the chart sheaf to the line. Restriction along the infinitesimal coordinate ray gives the usual partial derivative by KL uniqueness. The ray is defined in the open chart. Extending a metric across the boundary of $U$ is unnecessary.

1. [Perfection](../comparison/Perfect.lean) initially asks for an inverse by internal existential quantification. Two inverses agree after every change of parameter. The unique inverse descends, and [the chart comparison](../comparison/MetricEquiv.lean) gives a smooth inverse matrix. `Jet.from_perfect` characterizes this by existence and uniqueness of an inverse with the five laws of `LocalGeometry`.
2. [Six linked proofs](../comparison/jet.py) establish the finite coordinate system, Christoffel construction, extension to transport, curvature, Ricci and scalar contractions. [Specialize](../comparison/Specialize.lean) applies them to the same matrix and its derivatives. [Construct](../comparison/Construct.lean) identifies the component operations by typed substitution. Lean compares the closed goals by definitional equality before applying the certificates.
3. The [shift](../comparison/Along.lean) in the connection is evaluation at an actual displaced point. [Square](../comparison/Square.lean) computes the difference of the two orders of transport. [MixedRead](../comparison/MixedRead.lean) recovers the coefficient of the product of two independent infinitesimals by two uses of uniqueness. The comparison works over every parameter sheaf $X$, map $X\to U$ and proposed curvature map. It does not divide by a nilpotent.
4. [The residual certificate](../comparison/Packet.lean) identifies vanishing of a map with the equation at every generalized argument. [Field](../comparison/Field.lean) interprets it on pairs of paths with a common origin. [LocalEquation](../comparison/LocalEquation.lean) compares its chart components with the intrinsic equation using the computed contractions.

### Atlas, solutions and changes of variables

[Smooth](../comparison/Smooth.lean) proves six component comparisons, from the metric to the Einstein tensor. `connection_overlap` compares the two pullbacks of the connection on an overlap, including the Jacobian derivative. `curvature_overlap` gives the tensorial law. [Atlas](../comparison/Atlas.lean) compares the conjunction of the chart equations with the global equation.

[Applied](../comparison/Applied.lean) adds the five interpreted laws on each patch. `Jet.smooth` gives the ordinary tensor equation in both directions. `Jet.plots` identifies this presentation with the residual on the glued space. `Jet.correspondence` composes the resulting equivalences with [the earlier smooth-to-plot theorem](../GR/SheafCorrespondence.lean). Its `agrees` theorem says that passing back to plots gives exactly the earlier map. The earlier proof supplies the gluing and descent results. In particular this construction relies on that proof.

[Solutions](../comparison/Solutions.lean) checks both round trips and the induced equivalence after identifying observers with the same time orientation at fixed metric. [Naturality](../comparison/Naturality.lean) and [Covariance](../comparison/Covariance.lean) compare the pullback of actual metric and observer data with the ordinary transfer. `Jet.diffeomorphism` specializes the commuting square to a smooth diffeomorphism.

The [subsequent causal comparison](causal-conditions.md) recovers both signature and the observer test from the internal language.

## Scope of the result

In the pinned comparison, ToposProof supplies typed internal formulas and proofs for the chart laws and the residual. Lean supplies the smooth model, the atlas, comparison of charts, global gluing and the equivalences of solution types. `Jet.Solutions` uses `Formal.Lorentz` and `Formal.Observer` from the plot model. Global quantification over atlases and this solution equivalence are host constructions. In particular, the equivalence alone does not exhibit an internal object representing families of solutions over arbitrary parameters. It also makes no assertion that the solution type is inhabited for a given source.

## Reproduction

Use a clean checkout at one of the revisions below, Lean 4.37.0-rc1, the mathlib revision in `lake-manifest.json` and CPython 3.13.5. The commands run from the repository root.

```sh
lake exe cache get
python3 -I -S -B comparison/replay.py --jobs 1
python3 -B -m unittest -q
```

The replay builds local modules from source, audits their compiled declarations and rejects both a test axiom and an unsafe definition. The host allowance is `propext`, `Classical.choice` and `Quot.sound`. The linked chart plan uses eight commutative ring laws, KL, square-zero and the half law. The separate residual proof uses four additive laws in six packets (3,320 bytes). The byte checks concern the inputs actually passed to the interpreter.

Both chart runs use 140 TPW/1 packets, 617,398 bytes in total, with plan digest `6a573c02bb7fad61610c2f08b1a2a6c0a06de1aa870f6e0b8e52e6b38cbbc335`. The six targets are `coordinate_system`, `patch_symbols`, `patch_extension`, `patch_curvature`, `patch_ricci` and `patch_scalar`. The first eight applications are `certificate`, `local_geometry`, `perfect`, `smooth_comparison`, `global_equation`, `solutions`, `comparison_agrees` and `covariance`.

| Source | Modules | Declarations | Public theorems | Result |
|---|---:|---:|---:|---|
| [ff316de](https://github.com/hora-algebra/ToposProof/commit/ff316de8ac97d58b2a4f30547de2f80e2629fb5b) | 236 | 6,437 | 2,035 | Six targets and eight applications passed |
| [a65f8d1](https://github.com/hora-algebra/ToposProof/commit/a65f8d1c5a90e9f85760acd7bd202c82393e877f) | 241 | 6,487 | 2,060 | All of the above plus `square_readout`, `observed_curvature` and `square_iff` |

Both runs reported `TOPOSPROOF AUDIT PASS` and rejected both negative fixtures. Counts refer to the local Lean modules and their dependencies before the generated chart replay. The second revision also passed 130 Python tests, including a change of sign in the residual that the linker must reject.

An earlier exploratory build ran out of memory during the proof of the variation of the bilinear operation. [Factoring the proof](https://github.com/hora-algebra/ToposProof/commit/57e5fef001426b204e36b6908377247a29eb3968) through a general trilinearity result allowed both clean runs to finish. Only the successful pinned replays above count toward G3.
