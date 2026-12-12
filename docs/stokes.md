# Stokes on oriented cubical chains

[Milestone M2](../ROADMAP.md#m2) · [Forms](forms.md) · [Integral and boundary](../GR/CubicalStokes.lean) · [Orientation](../GR/IntegrationOrientation.lean)

Let $C$ be a finite integer combination of parametrized boxes in the spacetime sheaf, and let $\omega$ have degree one less than the dimension of the boxes. The theorem [Cubical.stokes](../GR/CubicalStokes.lean) proves

$$
\int_C d\omega = \int_{\partial C}\omega.
$$

The theorem applies even if the parametrization crosses several charts, intersects itself or has critical points. The integral of an exact form over a cycle is therefore zero.

## What is being integrated?

A cell of dimension $n$ consists of a closed box $[a,b]$ in $\mathbb R^n$, a parameter open $U$ containing that box and a morphism from the sheaf of $U$ to the spacetime sheaf. The smooth extension to $U$ is explicit data. A form pulls back to an internal path form on $U$. Evaluate its ordinary comparison on the ordered coordinate frame and integrate the resulting smooth real function on $[a,b]$. [BoxStokes](../GR/BoxStokes.lean) verifies integrability using compactness. A box may have a zero side length.

An upper face in direction $i$ has sign $(-1)^i$ with indices starting at zero. Its lower face has the opposite sign. Each face retains the other coordinates in their original order. Its parameter open is the preimage of $U$ under [coordinate insertion](../GR/OrientedBox.lean). For example, on an oriented rectangle with coordinates $x,y$ the four contributions are right minus left, then bottom minus top. For $\omega=P\,dx+Q\,dy$ this gives the positive boundary integral of $P\,dx+Q\,dy$ and the interior integrand $\partial_x Q-\partial_y P$.

## Proof

1. Restriction to a face is pullback by the affine insertion map. Its derivative sends each coordinate vector to the corresponding retained vector. The face integrand thus evaluates the original form with one coordinate direction omitted.
2. Give the component omitting direction $i$ the sign $(-1)^i$. The sum of the coordinate derivatives of these signed components is the top component of $d\omega$ by the comparison in [ExteriorDerivative](../GR/ExteriorDerivative.lean). Apply mathlib's divergence theorem for boxes, with empty exceptional set.
3. [SheafExterior](../GR/SheafExterior.lean) allows differentiation before pulling back to the parameter domain. Extend the identity to the free abelian group on cells. Pushforward of chains commutes with boundary and is adjoint to pullback under integration.

[BoundarySquared](../GR/BoundarySquared.lean) proves $\partial^2 C=0$ independently in the free abelian group. [CubicalFaces](../GR/CubicalFaces.lean) verifies equality of the two iterated faces including their domains of definition and parametrizations. An involution pairs the terms with opposite incidences.

## Reparametrization and scope

For a smooth map of parameter opens that sends one closed box bijectively to the other, [Cell.preserve and Cell.reverse](../GR/IntegrationOrientation.lean) prove invariance when the Jacobian determinant is everywhere nonnegative on the box and sign reversal when it is everywhere nonpositive. The determinant formula for a top form and the ordinary change of variables theorem give the result. The map may have zero determinant at some points.

The integral here is real-valued. The proof uses ordinary measure theory after computing the pullback of a synthetic form. The chain has a specified geometric boundary and orientation. Applying this result to an abstract manifold with boundary would also require a suitable fundamental chain or a separate integration construction. No assertion of existence of such a chain for every manifold is needed here.
