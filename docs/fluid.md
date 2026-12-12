# Relativistic fluids on infinitesimal paths

[Overview](../README.md) · [Main theorems](../GR/PerfectFluid.lean) · [Path equations](../GR/IntrinsicFluid.lean) · [Divergence](divergence.md)

Let $u$ be a velocity section with $g(u,u)=-1$ at every generalized point, $e$ the rest-frame energy density and $p$ the pressure. The [perfect fluid stress](../GR/FluidTensor.lean) is characterized on any two paths by

$$
T(v,w)=(e+p)g(v,u)g(w,u)+p\,g(v,w).
$$

Its chart expressions agree on overlaps by [FluidAtlas](../GR/FluidAtlas.lean). A comoving observer measures $T(u,u)=e$. For a path $v$ orthogonal to $u$, the measured stress is $p\,g(v,w)$ for every second argument $w$.

## Conservation in two projections

Apply the connector to the velocity section evaluated along a path $v$. The resulting endomorphism $B(v)=\nabla_v u$ has [trace](../GR/VelocityGradient.lean) $\theta$ in every finite frame. Evaluating it on $u$ gives the acceleration $a$. Since $g(u,u)$ is constant, $g(u,a)=0$. The center of the proof is the [divergence identity](../GR/FluidStress.lean)

$$
(\operatorname{div} T)(w)=
\big( u(e)+(e+p)\theta\big)g(u,w)
+ (e+p)g(a,w)+dp(w)+u(p)g(u,w).
$$

Take $w=u$. The last three terms cancel and the energy equation follows. Subtracting the energy term leaves Euler's equation. Conversely, the two equations force the entire divergence to vanish. [fluid_balance](../GR/PerfectFluid.lean) states the equivalence with no reference to a chart. [FluidEuler](../GR/FluidEuler.lean) gives the coefficient proof. [IntrinsicFluid](../GR/IntrinsicFluid.lean) and [EulerPaths](../GR/EulerPaths.lean) identify every term in the path formulation, including the converse on the generic point of each chart.

## Consequences and limits

For real constants $\Lambda$ and $\kappa\ne0$, [einstein_fluid](../GR/PerfectFluid.lean) deduces both equations from the intrinsic Einstein equation. [stationary_fluid](../GR/PerfectFluid.lean) starts with the integrated Hilbert variation and prescribed fluid virtual work. If $p=0$ and $e$ is a unit, [dust_free_fall](../GR/PerfectFluid.lean) gives zero acceleration on every path of the velocity field. In the general fluid theorem no division by $e+p$ occurs.

These are smooth balance laws. They impose no equation of state, energy inequalities or choice of future direction, and do not address shocks, weak solutions or the existence of an Einstein–Euler evolution.
