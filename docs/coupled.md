# The Einstein–Maxwell action over the dual numbers

[Overview](../README.md) · [Joint action and equivalence](../GR/JointAction.lean) · [Gravitational variation](action.md) · [Electromagnetic stress](maxwell.md)

For a Lorentz metric $g$, inverse $h$, volume coefficient $\rho=\sqrt{-\det g}$ and closed two-form $F$, set

$$
S_W(g,F)=\int_W \rho\left(R-2\Lambda-\frac{\kappa}{2} F^{ij}F_{ij}\right)d^4x.
$$

Assume that $\kappa$ is infinitesimally constant and invertible. On every coordinate box consider the simultaneous variation

$$
h\longmapsto h+\varepsilon K,\qquad
F\longmapsto F+\varepsilon\,dB,\qquad \varepsilon^2=0.
$$

Here $K$ is symmetric, with zero first jet on the faces. The one-form $B$ has zero values on the faces. A [chart one-form](../GR/ExactDirections.lean) is exactly a smooth coefficient covector, and its exterior derivative has the expected curl. [Closedness of the varied field](../GR/MaxwellPotential.lean) follows from commuting partials. This argument allows a nonexact background field.

**Theorem.** [einstein_maxwell_critical](../GR/JointAction.lean) proves that the intrinsic Einstein equation with electromagnetic stress together with the source-free Maxwell equations is equivalent to closedness of $F$ and vanishing of the first-order coefficient of this action for all such variations. The homogeneous Maxwell equation is a restriction on admissible fields. This is a local variational principle with a prescribed class of boundary tests.

## Metric direction

[DualDensity](../GR/DualDensity.lean) shows that every compatible lift has $\delta\rho=-\rho K^{ij}g_{ij}/2$. The two inverse metrics used in $F^{ij}F_{ij}$ give [equal contributions](../GR/MaxwellKinetic.lean). Combining them gives the [Maxwell stress pairing](../GR/ElectromagneticAction.lean). The resulting first variation in the metric direction is

$$
\int_W \rho K^{ij}(E_{ij}-\kappa T_{ij})\,d^4x
$$

once the boundary jet is fixed. The [localization proof](../GR/EinsteinMaxwellAction.lean) then applies to the metric equation. This supplies the virtual work in the gravitational theorem directly from the electromagnetic term.

## Field direction

Write $B=g(v,-)$ and $J_j=\nabla^i F_{ij}$. The two factors of the field strength and the antisymmetry of $F$ give [the coefficient calculation](../GR/FieldKinetic.lean). [MaxwellParts](../GR/MaxwellParts.lean) expresses the contribution as a divergence and a current term. With $P^i=2\kappa\rho h^{ij} F_{jb}v^b$ the result is

$$
\delta_B S_W=\int_W 2\kappa\rho J_j v^j\,d^4x -
  \int_{\partial W}\iota_P(d^4x).
$$

The [signed face integral](../GR/PotentialAction.lean) vanishes for the chosen variations. Localizing one component at a time with the squared face polynomial yields [the source-free equation](../GR/FieldStationary.lean). Invertibility of $\kappa$ is used in this direction. At $\kappa=0$ the action would be independent of the field strength.

## One functional

[JointVariation](../GR/JointVariation.lean) checks the mixed products in the dual-number ring. [joint_base](../GR/JointAction.lean) recovers the original integral and [joint_first](../GR/JointAction.lean) proves additivity of the two tangent contributions. [joint_split](../GR/JointAction.lean) verifies both implications by allowing either variation to be zero. [stationary_plots](../GR/EinsteinMaxwell.lean) gives the version with the Einstein equation on the sheaf of plots.
