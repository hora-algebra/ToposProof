# GR in SDG · Lean results

[ToposProof](../README.md) · [GR criteria](../ROADMAP.md) · [Reproduction](../README.md#reproduce-the-lean-check) · [日本語の研究報告](research-ja.pdf)

These results concern the Lean development at the 12 December 2026 checkpoint. They supply examples and comparison targets for ToposProof.

## Einstein solutions

**[Einstein solutions on the sheaf of plots](plots.md)** · [Lean equivalence](../GR/SheafCorrespondence.lean) · [Sheaf field equation](../GR/SheafEinstein.lean)

**[The coordinate-free Einstein equation](intrinsic.md)** · [Lean statement and equivalence](../GR/IntrinsicEinstein.lean) · [Smooth comparison](correspondence.md)

Transport two vectors across an arbitrary infinitesimal square in opposite orders. The mixed coefficient of their pairing determines the curvature. Two frame-independent traces then give the sourced Einstein equation. On a smooth four-manifold, its solutions with Lorentz signature and an observer correspond in both directions to ordinary smooth solutions. [Time orientation and locality](locality.md) removes the choice of a particular timelike observer and treats open restrictions. [Change of atlas](rechart.md) and [naturality on plots](plots.md#naturality-on-plots) prove the correspondence respects smooth diffeomorphisms. The sheaf version allows parameter domains that require several charts. The comparison leaves their existence for prescribed initial data open.

[The intrinsic Levi-Civita theorem](connection.md) characterizes the unique connection by a metric law on double paths and symmetry under the canonical flip. [Infinitesimal transport and the field equation](transport.md) proves the rectangle comparison and descent on overlaps. [Smooth stages and solution spaces](smooth.md) explains the hypotheses and the scope of the comparison. [Fields on the glued spacetime](fields.md) describes the comparison with sections of the tangent projection and the restriction to time-oriented Lorentz metrics.

## The action principle

[Integrated first variation](action.md) · [Boundary formula](../GR/HilbertAction.lean) · [Equivalence on spacetime plots](../GR/SpacetimeAction.lean)

On every closed coordinate box, vary the inverse metric over the dual numbers. The boundary term is the integral of an explicit flux form. Fixing the first jet of the variation on the faces removes this term. In vacuum, stationarity on all such boxes is equivalent to the Einstein equation with cosmological term. For a symmetric source the corresponding test uses prescribed virtual work.

[Conservation from parallel transport](divergence.md) · [Balance law](../GR/IntrinsicBalance.lean)

Parallel transport of both arguments of a stress tensor measures its covariant derivative. A trace independent of the frame gives the divergence. The intrinsic field equation implies stress conservation for constant cosmological term and constant invertible coupling.

[Perfect fluid equations](fluid.md) · [Energy balance, Euler and dust free fall](../GR/PerfectFluid.lean)

For a unit velocity field, energy balance and the relativistic Euler equation together are equivalent to conservation of perfect fluid stress. Pressureless dust with invertible energy density has zero acceleration.

[Maxwell fields](maxwell.md) · [Stress from path measurements](../GR/ElectromagneticStress.lean) · [Force law](../GR/MaxwellForce.lean)

The electromagnetic field is a two-form. Its stress is the unique pairing given by the metric trace adjustment of the quadratic field tensor. Source-free fields have conserved stress. With current, the divergence is the Lorentz force term in the stated convention.

[Coupled Einstein–Maxwell action](coupled.md) · [Joint variational theorem](../GR/JointAction.lean)

For a closed electromagnetic field and constant invertible coupling, stationarity of a single action under simultaneous metric and exact field variations is equivalent to the coupled equations. Here the electromagnetic stress follows by varying the action itself.

## Exact spacetimes and observations

[From metric coefficients to intrinsic solutions](solutions.md) · [Minkowski spacetime](../GR/Minkowski.lean) · [Complete inertial motion](../GR/InertialPaths.lean)

On a smooth open domain the Einstein equation defined by transport is equivalent to the coefficient equations. The proof includes both traces and the test at the generic point. In Minkowski spacetime a single infinitesimal path determines a straight line defined for all real time.

## Free fall and parallel transport

[Geodesics and transport over real time](motion.md) · [Maximal geodesic theorem](../GR/MaximalPlot.lean) · [Global parallel transport theorem](../GR/PlotTransport.lean)

A single infinitesimal path specifies both the initial position and the velocity. On a Hausdorff smooth spacetime it determines a unique geodesic on its maximal open interval. Along a prescribed smooth curve, parallel transport exists throughout the given connected open interval, preserves the metric and is linear. Both constructions allow curves passing through several charts.

## Exterior calculus

[Forms on spacetime plots](forms.md) · [Derivative and naturality](../GR/SheafExterior.lean)

An alternating function of infinitesimal paths defines a differential form. Alternating the infinitesimal slopes of its components gives the exterior derivative. It squares to zero and commutes with pullback by arbitrary morphisms of the spacetime sheaves.

[Stokes on oriented cubical chains](stokes.md) · [Integration theorem](../GR/CubicalStokes.lean) · [Boundary squared](../GR/BoundarySquared.lean)

For finite integer combinations of parametrized boxes, the integral of the exterior derivative equals the integral over the signed faces. The geometric boundary squares to zero. [Closed forms integrate equally over homologous chains](../GR/ChainPairing.lean). The sign of a change of parameters is governed by its Jacobian determinant.

## A test case where scalars miss geometry

Consider the metric $2du\\,dv+dx^2+dy^2+P(u,x,y)du^2$ with $P_{xx}+P_{yy}=0$. Assume that 2 is invertible for the vacuum interpretation. Over varying commutative $R$-algebras, [VacuumScalar.unique_base](../GR/VacuumScalar.lean#L98) proves that a scalar natural under all base changes and invariant under pointed polynomial isometries comes from a unique element of $R$.

The pointed boost replaces the profile by $t^2 P(p_u+t(u-p_u),x,y)$. Invert the polynomial parameter to obtain an isometry, descend the scalar equality by injectivity, then specialize at zero. The boost argument follows [H.-J. Schmidt, pp. 3–5](https://arxiv.org/pdf/gr-qc/9404037#page=3). No priority claim is made.

For $P=s(x^2-y^2)$ a curvature component is $-s$. When 2 is invertible, isometries [preserve the principal ideal generated by the amplitude](../GR/Moduli.lean#L34). Over local rings or domains under the same hypothesis, [the orbit criterion](../GR/LocalOrbit.lean#L81) is multiplication by a signed square of a unit. [DualOrbit](../GR/DualOrbit.lean) treats pure infinitesimal amplitudes over those bases. Fixing the reduced Jacobian at one point forces equality of the coefficients by [dual_at_point](../GR/Point.lean).

**Example.** Over the dual numbers of the field with five elements, $ε$ and $2ε$ generate the same ideal. All the scalars above agree, yet the two waves are inequivalent. See [five_nonseparation](../GR/Separation.lean).
