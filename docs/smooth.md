# A smooth model and the comparison of solutions

The comparison applies to every smooth manifold without boundary modelled on a finite real coordinate space in mathlib. Fix its preferred charts and take the entire intersection of every ordered pair. Specify a matching source tensor, cosmological term and coupling on this diagram.

[Spacetime.solutionSpace](../GR/SyntheticManifold.lean) gives a bijection

$$
\{g\mid G(g)+\Lambda g=\kappa S\}
\simeq
\{\tilde g\mid
\operatorname{Ric}(H)-\tfrac12\operatorname{tr}_{\tilde g}\operatorname{Ric}(H)\,\tilde g+
\tilde\Lambda\tilde g=\tilde\kappa\tilde S\}.
$$

On the left, ordinary smooth components are differentiated with Fréchet derivatives. On the right, components are natural maps from chart objects to a smooth line, derivatives are read off infinitesimal paths, and $H$ is the mixed coefficient of [parallel transport around a square](transport.md). The map acts on metrics, inverses and matching data in both directions. This result allows any signature. It compares solution **sets** for fixed sources. It does not assert that either set is inhabited or solve the Cauchy problem.

## How much smooth structure is assumed?

1. [SmoothStage](../GR/SmoothStage.lean) defines a category of test algebras. An object supplies real constants, a family of real reductions and a calculus of smooth operations on open domains. A tuple belongs to an open when every designated reduction belongs. Operations must respect projections, constants, reduction, substitution and a first order Taylor identity for square-zero displacements. These are explicit hypotheses on each object. Arrows respect the operations and pull back reductions.
2. [ChartStage](../GR/ChartStage.lean) constructs such an algebra from **every** open in a finite real coordinate space, using its ring of smooth functions. [TangentStage](../GR/TangentStage.lean), [TaylorStage](../GR/TaylorStage.lean) and [SmoothDual](../GR/SmoothDual.lean) prove closure under adjoining a dual number. The Taylor verification for an arbitrary square-zero element of a dual extension uses the symmetry of the smooth Hessian. Iterating gives independent infinitesimals with nonzero mixed term over a nontrivial base.
3. [Context](../GR/Context.lean) defines spaces as functors covariant in algebra extensions. It builds exponential objects, currying and the representable calculation. [InternalLogic](../GR/InternalLogic.lean) classifies stable predicates by cosieves and verifies the logical adjunctions for implication and quantifiers. The equality of a generic infinitesimal with zero is undecided in this semantics. Lean itself uses classical reasoning externally.
4. [InternalTangent](../GR/InternalTangent.lean) represents paths $D\to X$ at every stage $A$ by elements of $X(A[\varepsilon])$. In particular the Kock–Lawvere isomorphism $R^D\simeq R\times R$ is natural in context. The derivative in [SyntheticScalar](../GR/SyntheticScalar.lean) is the second coefficient of a scalar on such a path.
5. [StageLimits](../GR/StageLimits.lean) constructs compatible-tuple limits of small stage diagrams. [Microlinear](../GR/Microlinear.lean) proves unique gluing over these limits for chart objects, the line, $D$, coordinate vectors and chart tangents. [InfinitesimalFan](../GR/InfinitesimalFan.lean) glues axes over their common origin, with all products of the axis parameters zero. [TangentSum](../GR/TangentSum.lean) pulls the glued point back along a weighted diagonal. This yields linear combinations of vectors preserved by every morphism between spaces satisfying this particular gluing condition. In a curvature square, in contrast, the product of the two parameters is retained.

## How is the comparison proved?

[FullCharts](../GR/FullCharts.lean) proves that natural maps between open chart objects are precisely smooth maps, identifying ordinary maps that agree on the domain. Evaluation at the generic tuple recovers the smooth map. For scalars the correspondence is a ring equivalence commuting with restriction and differentiation. [DifferentialEquiv](../GR/DifferentialEquiv.lean) then transports the local metric, connection, curvature and field equation. [AtlasEquiv](../GR/AtlasEquiv.lean) conjugates the overlap maps and proves that the equalizers correspond. [GlobalFunctions](../GR/GlobalFunctions.lean) identifies the resulting scalar families with single globally smooth real functions on the manifold, using mathlib's ContMDiff.

The model is a presheaf semantics with specified smooth stages. No sheafification, well-adapted topos theorem, global frame, or assertion that all spaces preserve limits is implicit. Global tensors in this comparison are matching families. The separate [change-of-atlas theorem](rechart.md) handles the naturality of the comparison under diffeomorphisms using locally represented maps. An identification with other definitions of a smooth tensor bundle would require additional arguments.
