# Time orientation and locality

## Removing the preferred observer

At every real reduction of a generalized point, call a vector $v$ future causal for $u$ when $g(v,v)\le 0$ and $g(u,v)<0$. This excludes zero and includes future null vectors. For timelike $u,w$, [TimeCone](../GR/TimeCone.lean) proves

$$
g(u,w)<0 \quad\Longleftrightarrow\quad C^+_u=C^+_w
$$

when tested everywhere. In an orthonormal frame the spatial Cauchy–Schwarz inequality is proved by a sum of squares. For a timelike and a causal vector the sign test reduces to the sign of the product of the two time components. No choice of orthonormal frame appears in the resulting criterion.

[Oriented](../GR/Oriented.lean) quotients the solution type by equality of metrics and future cones. The future predicate descends to the quotient. The ordinary equivalence relation is tested by a single everywhere negative smooth pairing at a fixed metric. The equivalence `Spacetime.orientedCorrespondence` carries these quotients in both directions.

## Restriction of the field equation

Here an **étale** map induces a bijection on each tangent fibre, at every test algebra. For spaces admitting the finite fan constructions, [Etale](../GR/Etale.lean) transports linear combinations, frames, traces and metrics. [EtaleConnection](../GR/EtaleConnection.lean) lifts the connector along this bijection and proves that it remains natural. It also transports the unique horizontal lifts. [EtaleEinstein](../GR/EtaleEinstein.lean) then constructs the pullback of all curvature and trace witnesses, giving the general restriction theorem `Einstein.pull`.

For a smooth glued spacetime $X$, suppose $f_i:U_i\to X$ are such maps and their images **cover the ordinary points**. Then [Spacetime.einstein_local](../GR/EinsteinLocal.lean) states

$$
E(g,\Lambda,\kappa,S)\quad\Longleftrightarrow\quad
\forall i,\ E(f_i^*g,f_i^*\Lambda,f_i^*\kappa,f_i^*S).
$$

For the reverse implication, uniqueness on each domain identifies the local curvature data with the restriction of the global data. Bijections on tangent fibres recover the balance at every real point. The remaining identities are equalities of smooth natural functions in each chart. [RealStage](../GR/RealStage.lean) shows that these are detected by their real values. This last argument depends on smooth representability. It does not identify nilpotent elements with their real reductions.
