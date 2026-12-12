# Maxwell fields as alternating functions of paths

[Overview](../README.md) · [Source-free equations](../GR/MaxwellPaths.lean) · [Stress characterization](../GR/ElectromagneticStress.lean) · [Force with current](../GR/MaxwellForce.lean)

An electromagnetic field $F$ is a two-form on the glued spacetime. The [slot equivalence](../GR/TwoFormTensor.lean) turns its two paths into the two arguments of a covariant tensor. For the homogeneous equation use the exterior derivative. For the inhomogeneous equation use the [divergence measured by parallel transport](divergence.md).

$$
dF=0,\qquad \operatorname{div} F=J^\flat.
$$

At zero current both equations have intrinsic statements, [SourceFree](../GR/MaxwellPaths.lean). The first equation is [equivalent to the cyclic sum](../GR/MaxwellClosed.lean) of covariant derivatives for any torsion-free connection. The second tests all generalized points and final paths. If a global potential $A$ is supplied, $F=dA$ satisfies the first equation, and [the gauge change](../GR/MaxwellGauge.lean) $A\mapsto A+d\chi$ preserves both $F$ and its stress. Existence of a global potential is unnecessary for the field and stress laws.

## Measuring the stress

At a generalized point, use the metric to raise the covector $F(v,-)$, defining $L$ by $g(w,Lv)=F(v,w)$. Form the quadratic pairing $Q(v,w)=F(v,Lw)$ and let $s$ be its metric trace. Then

$$
T(v,w)=Q(v,w)-\tfrac14 s\,g(v,w).
$$

[ElectromagneticSquare](../GR/ElectromagneticSquare.lean) constructs $Q$ and proves uniqueness. [unique_stress](../GR/ElectromagneticStress.lean) proves existence and uniqueness of the pairing characterized by these tests. The construction uses [descent of the chart expressions](../GR/MaxwellAtlas.lean). In four dimensions the resulting tensor is symmetric and trace-free.

## Balance and sign

The current convention is $\nabla^i F_{ij}=g_{jk}J^k$. With this convention [lorentz_force](../GR/MaxwellForce.lean) gives, on every test path $v$,

$$
(\operatorname{div}T)(v)=F(v,J).
$$

[Source-free conservation](../GR/MaxwellPaths.lean) follows for every source-free Maxwell field, independently of whether the Einstein equation is imposed. The proof uses the covariant derivative on horizontal paths and the [algebraic stress identity](../GR/Maxwell.lean). These results establish balance for a field with the stated equations. They do not assert the existence of coupled Einstein–Maxwell developments from initial data.
