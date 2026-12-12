# Independence of the preferred smooth atlas

[Statement](../GR/NaturalComparison.lean) · [Diffeomorphisms](../GR/Rechart.lean) · [Oriented solutions](../GR/OrientedTransfer.lean) · [Proof map](../ROADMAP.md)

Let $d:M\to N$ be any mathlib smooth diffeomorphism between smooth four-manifolds without boundary, with model space $\mathbb R^4$ and underlying types in Lean's `Type`. The two preferred atlases may be entirely different. The identity on the underlying set between two compatible smooth presentations is a special case.

**Result.** Transport the source and the two scalar fields by $d^*$. Pullback gives an equivalence from the Einstein solutions on $N$ to those on $M$. It works with a chosen observer or with just the induced time orientation. The comparison from ordinary smooth solutions to solutions of the [intrinsic path equation](intrinsic.md) commutes with this operation.

| Object | Ordinary formula | Lean evidence |
|---|---|---|
| Scalar | $d^*f=f\circ d$ | [scalar_pull](../GR/ClassicalChange.lean) |
| Vector field | $D d_x((d^*V)_x)=V_{d(x)}$ | [vector_pull](../GR/ClassicalChange.lean) |
| Metric and source | $(d^*B)_x(v,w)=B_{d(x)}(D d_xv,D d_xw)$ | [metric_pull and covariant_pull](../GR/SmoothTransfer.lean) |
| Connection and curvature | The two pulled connectors agree, as do the curvature vectors, Ricci pairings and scalar curvature | [match_data and riemann_change](../GR/GeometricTransfer.lean) |
| Sourced equation | $E(g,\Lambda,\kappa,S)\iff E(d^*g,d^*\Lambda,d^*\kappa,d^*S)$ | [einstein_transfer](../GR/ChangeAtlas.lean) |
| Time orientation | The future cones and their equivalence classes correspond | [transferOrientation and alongDiffeomorph](../GR/OrientedTransfer.lean) |

In the vector and tensor rows the formulas are checked in every pair of preferred charts, on the entire open where the coordinate expression of $d$ is defined. The derivative there is mathlib's real Fréchet derivative.

## Why the local step is necessary

A generalized point of the glued **presheaf** has a representative in one chart. After a diffeomorphism its image may need many target charts on a single parameter open. A global map of those presheaves is therefore an inappropriate requirement.

[RealPoints](../GR/RealPoints.lean) recovers the ordinary manifold from the real stage. It also proves that maps from a represented smooth open into the glued object are determined by real values. This last assertion is about entire maps with smooth open source. It does not say individual generalized elements are determined by real values.

A [probe](../GR/LocalProbe.lean) is an étale map from a represented smooth open. It is bijective on tangent fibres at all stages. A locally represented map sends each probe, after open restriction around any parameter point, to a probe of the target with the prescribed real values. [Rechart](../GR/Rechart.lean) constructs such maps in both directions from $d$. The coordinate transitions and their inverses act on the full infinitesimal stages of these restrictions.

## How the fields move

[ChartTheory](../GR/ChartTheory.lean) separates two requirements on a type of field. Sections must glue over ordinary open covers, and compatible tests on probes must recover a unique global field. [ProbeTransfer](../GR/ProbeTransfer.lean) constructs the pullback by gluing. [LocalTransfer](../GR/LocalTransfer.lean) proves composition, agreement with actual étale maps and the equivalence for transformations with local inverses.

* [ScalarDescent](../GR/ScalarDescent.lean) treats scalars and all finite covariant ranks. [VectorTransfer](../GR/VectorTransfer.lean) handles tangent sections.
* [InverseDescent](../GR/InverseDescent.lean) and [MetricDescent](../GR/MetricDescent.lean) glue the inverse of a perfect pairing using its uniqueness.
* [ProbeAtlas](../GR/ProbeAtlas.lean) and [SpacetimeDescent](../GR/SpacetimeDescent.lean) reduce the second requirement to descent on the original atlas.
* [FrameLocality](../GR/FrameLocality.lean) lets the Lorentz test and the observer inequalities be checked on the real body. [Locality of the intrinsic equation](locality.md) controls the differential equation.

The ordinary transfer of solutions is defined by conjugating the synthetic transfer through the comparison. Consequently commutation of the square follows from the inverse laws. Its geometric content comes from the separate proofs of the four classical pullback formulas above. The result identifies the ordinary matching-family presentation with the path formulation. It does not quotient all solutions by diffeomorphisms, construct a development from initial data, or identify the presheaves for different atlases.
