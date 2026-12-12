# Exterior differentiation on spacetime plots

[Milestone M2](../ROADMAP.md#m2) · [The site](sheaf.md) · [Spacetime plots](plots.md) · [Main theorem](../GR/SheafExterior.lean)

Consider a smooth parametrization of a surface that crosses a spacetime chart boundary. Differentiating a one-form before pulling it back to the surface gives the same answer as differentiating the pullback. The argument applies to every degree, and in this model the equality holds at nilpotent parameters too.

## Forms as functions of paths

Put $D = \{d\in R\mid d^2=0\}$. An $n$-form evaluates $n$ paths $D\to X$ starting at the same point. The tuple includes its base point, so the definition also works in degree zero. The output lies in the smooth line $R$.

[PathForms](../GR/PathForms.lean) requires a natural multilinear function to vanish whenever two paths coincide, at every stage. A map acts on a tuple by postcomposition in each slot. This defines pullback without differentiability assumptions beyond those already encoded in the map of spaces.

The skew law on coordinate paths at real points suffices to prove alternation on a chart. Smooth functions agreeing at ordinary points have equal values after every substitution. Thus the skew law holds for the coefficient functions. For a repeated path, reindex the coordinate expansion by the transposition of the repeated slots. Its value is its own negative. Every stage is a real algebra, so this value vanishes. This argument does not assume that real evaluations distinguish nilpotent elements.

## How the derivative is defined

Let $e_i$ be the coordinate directions and write $a_r$ for evaluation on the tuple indexed by $r$. For an ordered list of $n+1$ indices the derivative has component

$$
(da)_{i_0\ldots i_n}
=\sum_{k=0}^n(-1)^k
\partial_{i_k} a_{i_0\ldots\widehat{i_k}\ldots i_n}.
$$

Here $\partial_i$ takes the coefficient of the generic infinitesimal in the value at $x+d e_i$. [SyntheticScalar](../GR/SyntheticScalar.lean) defines this operation on natural functions. [ExteriorDerivative](../GR/ExteriorDerivative.lean) assembles the resulting components into a tensor and proves it is alternating. The normalization has no factorial.

[FormBasis](../GR/FormBasis.lean) and [FormComparison](../GR/FormComparison.lean) convert these forms to smooth families of continuous alternating maps and back. The two conversions are inverse on the open domain. Pullback on real fibres acts by the Fréchet derivative in each slot. The formula above agrees with mathlib's exterior derivative on every chart. This supplies the comparison needed to use its theorems on second derivatives and pullback. The proof of $d^2=0$ is an equality of functions on infinitesimal paths.

## Beyond a single chart

[FormDescent](../GR/FormDescent.lean) glues the derivatives on the manifold atlas. A single plot of the associated sheaf need not lift to a single chart. [OpenForms](../GR/OpenForms.lean) glues forms on the parameter open. [FormPlots](../GR/FormPlots.lean) shows that the values of a function on internal path tuples agree if they do so over the members of such a cover. The argument shrinks the parameter domain simultaneously for all slots.

[SheafForms](../GR/SheafForms.lean) defines a form on the sheaf by one function of internal paths whose pullback along every smooth plot is a form on its parameter open. [SheafFormDescent](../GR/SheafFormDescent.lean) proves that these are precisely the forms obtained from the original atlas construction. In particular they satisfy simultaneous multilinearity on formal tests and alternation on all internal path tuples.

The main statements in [SheafExterior](../GR/SheafExterior.lean) are in the namespace `GR.Synthetic.Formal.Forms`.

| Lean name | Statement |
|---|---|
| `param_d` | On every plot the derivative is computed by the parameter-domain formula. |
| `d_unique` | This property determines the derivative uniquely. |
| `d_d` | The second exterior derivative is the zero form. |
| `d_pull` | Every morphism of these spacetime sheaves commutes with exterior differentiation under pullback. |
| `ordinary_d` | The ordinary form read on a plot differentiates by mathlib's exterior derivative. |

The sheaf results use smooth manifolds without boundary in Lean's `Type`, with a finite real coordinate index type. Neither a metric nor a dimension of four is required.

## Products and integration

[ZeroForms](../GR/ZeroForms.lean) identifies scalars with zero-forms and evaluates their exterior derivatives on a single path. The value is precisely the coefficient of the first-order term in the scalar along that path.

For a form of degree $p$ and a form of degree $q$, concatenate their arguments, sum with the signs of all permutations and divide by $p!q!$. [TensorProduct](../GR/TensorProduct.lean) proves that concatenation and rearrangement preserve the fan identities. [ExteriorProduct](../GR/ExteriorProduct.lean) verifies alternation by pairing opposite summands. [SheafWedge](../GR/SheafWedge.lean) defines this product directly on internal paths and proves it commutes with pullback and with reading the form on a plot. For example [CoordinateArea](../GR/CoordinateArea.lean) proves at every stage that

$$
(dx^i\wedge dx^j)(v,w)=v_iw_j-w_iv_j.
$$

[SheafFormLinearity](../GR/SheafFormLinearity.lean) proves real linearity of the exterior derivative. [ChainPairing](../GR/ChainPairing.lean) proves real linearity of integration in the form. By [Stokes](stokes.md), closed forms take equal values on homologous chains, and the integral on a cycle is unchanged by adding an exact form. These statements use explicit boundary and primitive witnesses. They make no claim of a de Rham isomorphism.
