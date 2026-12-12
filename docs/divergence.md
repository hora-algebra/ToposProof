# Measuring stress conservation with paths

[Overview](../README.md) · [Definition of divergence](../GR/PathDivergence.lean) · [Field balance](../GR/IntrinsicBalance.lean) · [Naturality](../GR/DivergenceIsometry.lean)

Let $x$ be a generalized point and $a,b,w$ three infinitesimal paths at $x$. For a bilinear tensor $T$, extend $b$ and $w$ in parallel along $a$ using the unique horizontal double paths of the metric connection. Evaluate $T$ on the two lifted arguments at the endpoint. The coefficient of $\varepsilon$ in that number is

$$
D_T(a,b,w)=(\nabla_a T)(b,w).
$$

The [horizontal slope calculation](../GR/HorizontalSlope.lean) allows a nonsymmetric $T$. [PathCovariant](../GR/PathCovariant.lean) proves this prescription gives the usual covariant derivative in every chart, for arbitrary generalized points. Both arguments move. Keeping their components constant would omit the two connection terms.

## The trace

For fixed $w$ let $L_w$ satisfy $g(a,L_w b)=D_T(a,b,w)$ for every $a,b$. [DivergesAt](../GR/PathDivergence.lean) asks for such an endomorphism with trace $r$ in **every** finite frame. Nondegeneracy gives uniqueness. [PairTrace](../GR/PairTrace.lean) and [FibreTrace](../GR/FibreTrace.lean) prove that calculating the trace in one coordinate frame suffices. Its value is

$$
r=w^j h^{ki}\nabla_k T_{ij},
\qquad h=g^{-1}.
$$

The condition `Conserved g T` sets this number to zero for every stage, point and final path. [conserved_iff](../GR/PathDivergence.lean) proves both directions of the comparison with the chart equation. Testing at the generic point recovers all coefficient functions. [conservation_pull](../GR/DivergenceIsometry.lean) preserves this condition along étale isometries without assuming surjectivity on points.

## What the field equation implies

Suppose $\kappa$ is infinitesimally constant and the intrinsic Einstein equation holds. Then [source_balance](../GR/IntrinsicBalance.lean) proves

$$
\kappa(x)\,r = d\Lambda_x(w).
$$

If $\Lambda$ is also infinitesimally constant and $\kappa$ is a unit, the source is conserved. A nonzero real coupling always works. An arbitrary nonzero element of a ring with infinitesimals can be a zero divisor, so cancellation requires care. The theorem with variable $\Lambda$ keeps the product intact.
