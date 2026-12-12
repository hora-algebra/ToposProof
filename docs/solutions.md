# Exact spacetimes from metric coefficients

[Overview](../README.md) · [Proof targets](../ROADMAP.md#m6) · [Intrinsic equation](intrinsic.md) · [Motion](motion.md)

## Reading a chart as a spacetime

Let $U$ be an open set in real coordinate space. A scalar on its synthetic version assigns an element of the test algebra to every generalized point, naturally in the algebra. In this model the scalar ring is isomorphic to $C^\infty(U)$. This lets us test an equality of natural scalars on ordinary points and then use it on every nilpotent extension. In particular a nowhere-zero smooth function has an inverse in that ring. [OpenScalars](../GR/OpenScalars.lean) gives the product and derivative identities for this inverse.

Take symmetric, mutually inverse matrices $g,h$ over the scalar ring. The steps from entries to the field equation are as follows.

1. [OpenRicci](../GR/OpenRicci.lean) reconstructs the bilinear pairing on infinitesimal paths. For a compatible connector, transport around two routes measures a vector. The trace of $a\mapsto R(a,w)v$ is the bilinear pairing with the Ricci matrix. Another frame-independent trace yields the scalar curvature.
2. [OpenEinstein](../GR/OpenEinstein.lean) constructs the unique auxiliary data used by the intrinsic equation. The theorem `Patch.einstein_iff` identifies this equation with the coefficient equations. The reverse test uses pairs of coordinate directions at the generic point of $U$, whose algebra is the ring of smooth functions itself.
3. [OpenLorentz](../GR/OpenLorentz.lean) compares the signature and observer tests at all real reductions with the tests at ordinary points. [Diagonal](../GR/Diagonal.lean) builds an orthonormal frame for diagonal entries of signs $(-,+,+,+)$ by rescaling the axes.

This works on an open domain with its own functions. There is no requirement that the coefficients admit a smooth extension to the boundary.

## Minkowski spacetime

On all of $\mathbb R^4$, [Minkowski](../GR/Minkowski.lean) uses $g=\operatorname{diag}(-1,1,1,1)$ and the unit observer $\partial_0$. The Christoffel coefficients vanish. The measured curvature vector is zero for every pair of paths, test vector and generalized point. The metric and observer give an element of the intrinsic vacuum solution space with zero cosmological term.

[InertialPaths](../GR/InertialPaths.lean) proves global existence and uniqueness in the following precise sense. At any time $a$, one infinitesimal path at the real stage prescribes the initial point $p$ and velocity $v$. The straight line $p+(t-a)v$ is in free fall for every real $t$. Every other free fall from that datum on a connected open time interval containing $a$ is its restriction. The equality of the curves as natural maps includes thickened times.
