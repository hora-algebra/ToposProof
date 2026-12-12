# Geodesics and parallel transport over real time

[Maximal geodesic](../GR/MaximalPlot.lean) · [Parallel extension](../GR/PlotTransport.lean) · [The metric and connector](connection.md) · [Sheaf of plots](plots.md) · [Milestones](../ROADMAP.md#m3)

Consider a finite-dimensional smooth manifold without boundary with a smooth nondegenerate symmetric metric. The results apply to Lorentz metrics and do not need the Einstein equation. Write $X$ for the sheaf of plots, $D$ for the square-zero infinitesimals and $TX=X^D$. Initial data are given at a real time. The target of a velocity is the **internal** path space.

## Two theorems

**Parallel transport.** Fix a smooth curve $c$ on a connected open real interval $J$, an instant $a\in J$ and a tangent $q$ based at $c(a)$. There is exactly one horizontal field along $c$ over all of $J$ whose value at $a$ is $q$. The curve may cross chart boundaries and its velocity may vanish.

**Free fall.** Assume in addition that the manifold is Hausdorff. Given any real $a$ and any tangent $q$, there is a geodesic with velocity $q$ at $a$ on a maximal connected open interval $J$ containing $a$. For every other such solution on a connected open interval $L$ containing $a$, one has $L\subseteq J$ and equality with the restriction of the maximal curve on $L$. Equality holds as maps on all stages. The foot of the initial tangent supplies the initial position.

The two final statements are [`Motion.plot_transport`](../GR/PlotTransport.lean) and [`Motion.maximal_plot`](../GR/MaximalPlot.lean) in the namespace `GR.Synthetic`. The sheaf statements use small manifolds, with index type and manifold in Lean's `Type`. The germ formulation also allows larger manifold universes.

## What equation is solved?

Let $K:T^2X\to TX$ be the Levi-Civita connector. Denote the zero section by $0_X$ and evaluation at the zero infinitesimal by $p:TX\to X$. The [unit clock](../GR/Clock.lean) at $t$ is the map $d\mapsto t+d$. Composing it with a curve gives the velocity $\dot c$. For a curve $w$ of tangent vectors the equations are

$$
p\circ w=c,\qquad K\circ\dot w=0_X\circ c.
$$

Setting $w=\dot c$ gives the geodesic equation. [PlotVelocity](../GR/PlotVelocity.lean) expresses these conditions as equalities of maps into the sheaf of plots and its internal path object. A map from the represented open interval into a sheaf extends uniquely to its sheafification by [Sheafification](../GR/Sheafification.lean). [PlotCurves](../GR/PlotCurves.lean) proves effective descent using local representatives. The plotted path can require many different charts.

To read the equation in a chart, take the infinitesimal path representing $w(t+d)$. Its coefficients of $d$, $e$ and $de$ are respectively $\dot x(t)$, $w(t)$ and $\dot w(t)$, where $x$ denotes the position in coordinates. The connector adds the Christoffel term to the mixed coefficient. [CurveComponents](../GR/CurveComponents.lean) and [CurveEquation](../GR/CurveEquation.lean) prove both directions of the comparison

$$
K(\dot w)=0_X(c)\quad\Longleftrightarrow\quad
\dot w^k=-\sum_{i,j}\Gamma^k_{ij}(x)\,\dot x^i w^j.
$$

Real evaluations detect the equality of these smooth maps from an open interval. This step uses representability and separation. It would fail as a general assertion that real reductions determine individual nilpotent elements.

## Why the two existence intervals differ

For **parallel transport**, the curve is prescribed. The equation has the form $w'=A(t)w$. [LinearEvolution](../GR/LinearEvolution.lean) solves the operator equation $B'=A(t)B$ with initial value the identity. Invertibility is open. Near each time, the same fundamental operator therefore solves every initial value at every starting time in a smaller interval. [GlobalEvolution](../GR/GlobalEvolution.lean) proves this condition suffices to cover the full connected interval. It requires no uniform bound over unbounded time.

For **geodesics**, the position and velocity evolve together under the smooth spray $(x,v)\mapsto (v,-\Gamma_x(v,v))$. Local existence uses the Picard-Lindelöf theorem in mathlib. [SmoothEvolution](../GR/SmoothEvolution.lean) proves smoothness by induction on derivative order, and [Continuation](../GR/Continuation.lean) constructs the maximal solution by gluing. The spray is generally nonlinear. Maximality permits a finite endpoint.

[GeodesicGerm](../GR/GeodesicGerm.lean) represents a solution near any time in any chart containing its base there. [ManifoldGeodesic](../GR/ManifoldGeodesic.lean) uses Hausdorff separation when two limiting bases differ. For equal bases it compares the states in a common chart. This yields uniqueness across chart changes. [PlotGeodesic](../GR/PlotGeodesic.lean) converts between these local states and single curves into the sheaf.

## Conservation and scope

[ManifoldPaths](../GR/ManifoldPaths.lean) proves equivalence with mathlib's ordinary smooth paths on an open interval. [GlobalParallel](../GR/GlobalParallel.lean) proves the identity and composition laws for transport along a fixed curve. For parallel fields $v,w$, the metric law for the two squares along their common base gives $\frac{d}{dt}g(v,w)=0$. [AlongCurve](../GR/AlongCurve.lean) proves this from compatibility. [ParallelMetric](../GR/ParallelMetric.lean) gives the global isometry law and preservation of arbitrary finite linear combinations. A geodesic's velocity is parallel by [`Falls.parallel`](../GR/GeodesicGerm.lean).

These results use ordinary analysis to **prove** existence for the synthetic equations. They do not assume an internal integration axiom. They do not prove smooth dependence on arbitrary generalized initial parameters, geodesic completeness of particular metrics, or existence and uniqueness for the Einstein partial differential equations.
