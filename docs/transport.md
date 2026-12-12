# Reading the gravitational field with infinitesimal transports

The local scalar ring $A$ carries commuting coordinate derivations. A parameter
algebra $B$ can vary independently. A curve has a pullback $f:A→B$, a
derivation $∂$ on $B$, and components $v^i$ satisfying the chain rule.
This includes curves on a restricted open as well as formal curves. All sums
below are finite. Only the Levi-Civita and Einstein steps require a half.

## Starting from arrows

[MicroConnection](../GR/MicroConnection.lean) starts with an identity-reducing
matrix on each generic coordinate edge. It sends endpoint components **back**
to the starting frame. The inverse is obtained by changing the sign of the
infinitesimal. Two conditions suffice.

1. Stepping in direction $i$ and then along the forward transport of direction
   $j$ must reach the same corner as doing this in the other order.
2. The Gram matrix of the transported frame at the start must agree with the
   metric evaluated at the endpoint.

Projecting to the mixed coefficient in the first condition gives symmetry of
the connection coefficients. Projecting to the slope in the second gives metric
compatibility. Conversely these equations imply the two arrow equalities.
For a symmetric invertible metric, `MicroConnection.unique` proves existence and
uniqueness of such matrices. The coefficients are exactly those in the Koszul
formula. The inverse assertion for matrices is in
[TransportTensor](../GR/TransportTensor.lean).

## How to read a circuit

For $t^2=0$ the endpoint map is the ring homomorphism $x↦x+t∂x$.
To compare a section with its starting value, first evaluate it at this endpoint
and then apply the backward arrow. [Edge](../GR/Edge.lean) proves

$$
B_p(t)w = (1+tΓ(v))(w+t∂w)=w+t∇_p w.
$$

[EdgeMetric](../GR/EdgeMetric.lean) proves the endpoint isometry for arbitrary
vectors over $B$. [EdgeChart](../GR/EdgeChart.lean) places the Jacobian at the
appropriate end of each edge. The geodesic equation is equivalent to the
velocity being fixed by the backward shift at the generic infinitesimal.

For a surface, the two derivations commute and the mixed velocities agree.
Assume $t^2=u^2=0$ and both parameters are constant for both derivations.
[Rectangle](../GR/Rectangle.lean) proves that scalars return unchanged and

$$
B_p(t) B_q(u) B_p(-t) B_q(-u) w = w+tu R(p,q)w.
$$

Operators act on sections from right to left. This fixes the sign. This proof
uses the actual four shifts. Their difference before closing the loop is the
commutator. The remaining terms die by the two square-zero identities.
[GenericSquare](../GR/GenericSquare.lean) prolongs $B$ twice. In
$B[t,u]/(t^2,u^2)$ the mixed projection of $tu x$ is the constant projection of
$x$. This recovers curvature without dividing by $tu$.

## Taking traces

[LoopCurvature](../GR/LoopCurvature.lean) applies these observations to the
coordinate directions and basis sections. `loopR_eq` proves equality with the
existing Riemann tensor, for any connection. `flat_iff_loops` tests all sections.
On any atlas the loop tensor matches on overlaps, its contractions give the
Ricci tensor and scalar curvature, and `Atlas.Geometry.loop_field_iff` is an
equivalence with the global Einstein equation including matter and cosmological
term. [TransportTensor](../GR/TransportTensor.lean) uses the matrix on output
slots and the inverse on input slots to transport a tensor. The slope gives
the covariant derivative. The two Bianchi identities and the divergence law
follow for these transported tensors, including the correction for variable Λ.

This result is local in the infinitesimal directions, with descent along the
given overlap diagram. It does not integrate an arbitrary connection along
finite paths or establish a Cauchy development theorem.
