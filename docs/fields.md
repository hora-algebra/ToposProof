# Points, fields and observers on the glued spacetime

## Why the overlap relation matters

Take the preferred charts of a smooth manifold $M$. At each test algebra $A$, start with a disjoint union of tuples in the chart targets. Identify two tuples when one comes from the other by smooth substitution on the common open. Comparing only their real reductions would collapse distinct tangent vectors.

[OverlapMaps](../GR/OverlapMaps.lean) identifies the two substitutions with the actual legs of the atlas diagram. [AtlasCocycle](../GR/AtlasCocycle.lean) proves transitivity on triple intersections. [GluedSpace](../GR/GluedSpace.lean) forms the quotient, proves that each chart maps injectively into it, and verifies the universal property for maps out. A path with a specified starting chart lifts uniquely to that chart.

[GluedLimits](../GR/GluedLimits.lean) proves a gluing theorem for every nonempty connected diagram of test algebras whose arrows cover real reductions. This includes the fans used to add tangent vectors. A chart containing all reductions at one vertex contains those at every vertex. The chart theorem then supplies a unique point over the limit. The connectedness hypothesis avoids requiring a single chart to contain unrelated points in distant regions of a manifold.

These statements concern a presheaf colimit. Each generalized point here has one chart representative. A plot from a large parameter space into $M$ may require several charts. The construction itself makes no assertion that every such plot is a point at the parameter stage.

## What is a vector field?

For a space $X$, a vector field is a section of $X^D\to X$ using the [path representation](smooth.md). Acting on a scalar means extracting the first-order coefficient after applying the scalar to this path. [VectorField](../GR/VectorField.lean) proves the product rule directly by multiplying dual numbers. On a smooth open the sections are exactly the smooth tuples. [PathFields](../GR/PathFields.lean) proves the equivalence between tangent-relatedness and intertwining all scalar actions for maps into charts. It also proves that related fields have related brackets.

[GluedFields](../GR/GluedFields.lean) proves the following global correspondences for the glued object.

| Synthetic datum | Ordinary description | Lean name in Spacetime |
|---|---|---|
| Natural scalar | Globally smooth real function on $M$ | manifoldScalars |
| Section of the tangent projection | Matching smooth vector fields | manifoldFields |
| Action of a section | Directional differentiation in each chart | action |
| Lie bracket acting on a scalar | Commutator of scalar actions | globalLie_operate |

[AtlasVector](../GR/AtlasVector.lean) and [AtlasConnection](../GR/AtlasConnection.lean) realize the contraction, Lie bracket and covariant derivative on matching fields and compare them in the two presentations. [FieldCalculus](../GR/FieldCalculus.lean) proves the Jacobi identity and the noncommuting-field version of the curvature formula

$$
[\nabla_U,\nabla_V]W-\nabla_{[U,V]}W=H(U,V)W.
$$

Here $H$ is read from the infinitesimal rectangle. The correction term disappears for commuting coordinate vectors. The comparison holds for arbitrary fields, including ones with no common coordinate frame.

## Time and signature

[TimeOrientation](../GR/TimeOrientation.lean) works in four dimensions. At every real reduction the metric must admit an invertible linear frame with Gram matrix $\operatorname{diag}(-1,1,1,1)$. A chosen smooth global timelike field selects a time orientation. The frame itself may depend on the point. The proof imposes no order on a nilpotent ring.

**Spacetime.observedSolutions** restricts the [bijection of Einstein solutions](smooth.md) to these Lorentz metrics together with their timelike fields. The coupling and source are fixed. The observer is part of each solution in this statement. The theorem **time_orientable** also preserves and reflects existence of such a field without choosing one in the statement.
