# The Einstein equation from two infinitesimal journeys

[Main theorem](../GR/IntrinsicEinstein.lean) · [The connection](connection.md) · [Smooth comparison](correspondence.md) · [Coverage](../ROADMAP.md)

The inputs are a space $X$, a symmetric perfect pairing $g$ on its tangent paths, two scalar fields $\Lambda,\kappa$ and a bilinear source $S$. The predicate `GR.Synthetic.Einstein` uses no chosen chart, coordinate derivative or background connection. It quantifies over natural data determined by the following tests. Their existence and uniqueness are proved on the glued smooth objects of the project.

## 1. Transport

A tangent vector at $x$ is a path from the square-zero infinitesimal $D$ starting at $x$. The [Levi-Civita connector](connection.md) assigns a vector to each double path. It is symmetric under exchanging the two infinitesimal directions and differentiates the pairing by the product rule.

Fix two initial sides $a,r$ at $x$. There is a unique square with these sides on which the connector vanishes. Its second side, viewed along the first, is parallel transport of $r$ along $a$. In Lean, `Connector.Complete` refers to existence and uniqueness of these infinitesimal lifts. It carries no assertion about geodesic completeness over real time.

## 2. Curvature from an observation

Choose **any** square $s$ with initial sides $a,b$. Transport $t$ along $a$ and then along the varying second side of $s$. Denote the result by $P_s t$. Carry $r$ in the opposite order and denote the result, reindexed at the same corner, by $Q_s r$. For infinitesimals $d,e$ with $d^2=e^2=0$, read the coefficient of $de$ in their pairing. Define $R(a,b)r$ by

$$
g(R(a,b)r,t) = [de]\,g(Q_s r,P_s t)
$$

for every $s,t$. This fixes the sign convention. The definition only compares vectors in a common fibre.

[ChartRoutes](../GR/ChartRoutes.lean) proves that the common terms of the two lifts, including the arbitrary mixed coefficient of the base square, cancel. Their difference in a chart is $de$ times the usual curvature action. Pairing two vectors transported in the same order preserves their initial pairing. [RouteObservation](../GR/RouteObservation.lean) combines these facts. [MeasuredCurvature](../GR/MeasuredCurvature.lean) proves uniqueness, independence of $s$, existence on the glued space and preservation by étale isometries.

## 3. Two traces

At every generalized point take the trace of the endomorphism $a\mapsto R(a,w)v$ to obtain $\mathrm{Ric}(v,w)$. Raise an index by requiring $g(v,Lw)=\mathrm{Ric}(v,w)$, then set $\mathcal R=\mathrm{tr}(L)$. The trace test quantifies over all finite frames. [FibreTrace](../GR/FibreTrace.lean) proves a computation in any one frame suffices. [RicciMeasurement](../GR/RicciMeasurement.lean) and [PathContraction](../GR/PathContraction.lean) identify the results with the two usual contractions over every test algebra.

## 4. Balance and the comparison theorem

Require at every generalized point and on every pair of paths

$$
\mathrm{Ric}(v,w) + (\Lambda-\tfrac12\mathcal R)g(v,w) = \kappa S(v,w).
$$

In [IntrinsicEinstein](../GR/IntrinsicEinstein.lean), `IntrinsicData.unique` gives uniqueness on any framed space with squares for each pair of initial sides. `Spacetime.uniqueData` supplies existence and uniqueness for the glued smooth models. The comparison `Spacetime.intrinsicCorrespondence` is a Lean equivalence, with inverses in both directions, for a fixed smooth four-manifold with its chosen atlas and fixed smooth scalar data and source. It includes Lorentz signature and a timelike observer. The ordinary side uses smooth matching families. The synthetic side uses natural maps on generalized points.

This is an equivalence of solution types, including the possibility that both types are empty. It does not solve the Einstein initial value problem. The internal predicate makes sense more widely than the class of objects on which these existence and comparison results have been proved. The model and the qualification on real reductions are described in [smooth stages](smooth.md).
