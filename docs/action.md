# From integrated action to the equation on infinitesimal paths

[Overview](../README.md) · [Stationarity](../GR/Stationary.lean) · [Spacetime comparison](../GR/SpacetimeAction.lean) · [Stokes](stokes.md)

For a smooth four-dimensional Lorentz metric and a symmetric source, the following conditions are equivalent.

1. The Einstein equation holds on all plots of the synthetic spacetime.
2. The equation holds on pairs of infinitesimal paths, with Ricci curvature measured by infinitesimal transport.
3. In each chart, the integrated first variation agrees with the prescribed virtual work on every closed coordinate box contained in the chart, for all symmetric inverse metric variations whose first jet vanishes on the boundary.

The equivalences are [plot_stationary and einstein_stationary](../GR/SpacetimeAction.lean). A single global orientation is unnecessary. All integrals used in the third condition are local. The argument applies to charts on a smooth manifold without boundary. The faces below belong to the test region.

## Two coefficients, one region

Let $h=g^{-1}$, $\rho=\sqrt{-\det g}$, and let $R$ denote scalar curvature. [LorentzDensity](../GR/LorentzDensity.lean) proves the determinant sign from a real Lorentz frame and constructs the unique positive smooth density coefficient. Its square identity holds on all generalized points. Put

$$
S_W(g)=\int_W \rho(R-2\Lambda)\,d^4x.
$$

Vary the inverse metric to $h+\varepsilon K$ with $\varepsilon^2=0$. Every symmetric $K$ admits a lifted metric and a compatible lift of the chosen square root. The [lifted Lagrangian](../GR/ActionDensity.lean) uses the Levi-Civita connection computed over the dual numbers. Differentiation acts on both coefficients and leaves the parameter fixed. Integrating both coefficients defines the [dual action](../GR/HilbertAction.lean). Its constant coefficient is exactly $S_W(g)$. Write $\delta S_W$ for its other coefficient.

With $C^a{}_{ij}=\delta\Gamma^a{}_{ij}$ and $E=\mathrm{Ric}+(\Lambda-R/2)g$, the formula is

$$
\delta S_W=\int_W\rho K^{ij}E_{ij}\,d^4x
 +\int_{\partial W}\iota_P(d^4x),\qquad
P^a=\rho(h^{ij} C^a{}_{ij}-h^{ai}C^b{}_{bi}).
$$

[VolumeElement](../GR/VolumeElement.lean) checks the sign of the omitted coordinate in the determinant. [VolumeFlux](../GR/VolumeFlux.lean) identifies the exterior derivative of the flux form with the infinitesimal divergence times coordinate volume. [WindowIntegral](../GR/WindowIntegral.lean) applies Stokes, integrating the pullbacks to the upper and lower faces. Thus the boundary term is an actual integral with the same signs as the geometric boundary operator.

## Boundary conditions and localization

For unrestricted $K$, [field_iff_boundary](../GR/HilbertAction.lean) retains the boundary integral on the virtual-work side. For the second version of the test, require $K=0$ and $\partial_a K=0$ for all $a$ along every face. The [lowered perturbation](../GR/ActionBoundary.lean) equals $-gKg$, so the connection variation and flux vanish there. The stationarity condition becomes

$$
\delta S_W=\int_W\rho K^{ij}\kappa T_{ij}\,d^4x.
$$

To see why these tests suffice, take an arbitrary symmetric $H$ and set $r=\rho H^{ij}(E_{ij}-\kappa T_{ij})$. In the box $W=[a,b]$ use

$$
B(x)=\prod_i(x^i-a^i)(b^i-x^i),\qquad K=B^2 r H.
$$

This [test](../GR/BoundaryTests.lean) fixes the first jet on every face and gives $\int_W B^2 r^2=0$. The integrand is continuous and nonnegative. It must vanish at each interior point by [strict positivity of the integral](../GR/WindowTests.lean). Every point lies in the interior of some admissible box. Equality of real readings on a chart determines its natural smooth scalars. The density is a unit and symmetric tests separate symmetric tensors, yielding $E=\kappa T$.

## Scope

[Vacuum stationarity](../GR/Stationary.lean) sets the variation of the gravitational action itself to zero, including the cosmological term. For a general prescribed source the comparison uses virtual work. The source term is an input to this theorem. The first-jet boundary condition is stronger than fixing only the induced metric. No Gibbons–Hawking–York term or claim about that weaker condition enters this proof. The parameter is square-zero, so this result concerns first variations and asserts neither finite variations nor minimality.
