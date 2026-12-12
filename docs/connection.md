# The metric connection as an operation on double paths

Let $X$ be the [glued smooth spacetime](fields.md). A double path is an element of $T^2 X$, equivalently a map from a square $D\times D$ in a varying context. It has two initial sides based at a common point and a canonical flip exchanging the parameters.

**[Spacetime.leviCivita](../GR/IntrinsicConnection.lean)** states that each symmetric perfect pairing of paths has a unique connector $K:T^2X\to TX$ over the centre satisfying the following two conditions.

* **Symmetry** requires the same answer after the flip.
* **Metric compatibility** uses two squares $Y$ and $Z$ with initial sides $(a,b)$ and $(a,c)$. Seen over the first side, they are two tangent vectors along $a$. Write $D_a g(Y,Z)$ for the linear coefficient of their pairing. Then

$$
D_a g(Y,Z) = g(KY,c) + g(b,KZ).
$$

The unknown is a natural map. No coefficient formula or linearity hypothesis on that map is used for uniqueness. The [flip](../GR/DoublePaths.lean) is induced by the universal property of the dual extension.

## Why three squares suffice

Fix $Y$ and a test vector $c$. Choose $Z$ as above and a third square $W$ with sides $(b,c)$. Denote the flip by a superscript $*$ and use the metric law three times. Symmetry cancels the two unwanted terms and leaves

$$
2g(KY,c) = D_a g(Y,Z) + D_b g(Y^*,W) - D_c g(Z^*,W^*).
$$

The constants in the test algebra include a half. The pairing separates vectors. This determines $KY$ for all $Y$. [Connector](../GR/Connector.lean) proves this argument for any space satisfying the stated separation and square-filling hypotheses.

## Construction and comparison

[ChartConnector](../GR/ChartConnector.lean) computes the connector for a chart. On a point $x+d v+e w+de b$ it returns the vector $b+\Gamma_x(v,w)$. [ConnectorMetric](../GR/ConnectorMetric.lean) verifies the metric law with the Levi-Civita coefficients. [IsometricPaths](../GR/IsometricPaths.lean) proves that maps bijective on all tangent fibres lift specified squares, and that an isometry of this kind preserves the three-square test. [ConnectorDescent](../GR/ConnectorDescent.lean) uses uniqueness of the tested vector to glue the local answers. No transformation formula for second derivatives of the overlap map has to be postulated.

For sections $V,W$, [ConnectorDerivative](../GR/ConnectorDerivative.lean) defines $\nabla_V W=K\circ TW\circ V$. It proves equality with the matching-family covariant derivative in both presentations. [Horizontal](../GR/Horizontal.lean) proves unique solvability of $KY=0$ for given sides on the glued space. [PathTransport](../GR/PathTransport.lean) evaluates these horizontal squares at a generic or specified infinitesimal parameter. The metric law gives preservation of pairings at each step. Extending an infinitesimal rule to a finite path requires a separate differential-equation argument.
