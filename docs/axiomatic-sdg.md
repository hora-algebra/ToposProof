# Synthetic calculus in the internal language

[G1, first test](../MILESTONES.md#g1) · 3/10. Tested
[5715e99](https://github.com/hora-algebra/ToposProof/tree/5715e99f87ac3cdb7388e0d01afb3380f74d0c7e)
with CPython 3.13.5. The proof objects are ordinary [theory books](theory.md).
They use no excluded middle, choice, NNO, global derivative selection or
sheaf model. This is the axiomatic part of SDG, following Kock,
*Synthetic Differential Geometry*, part I. For the existing model work
see [the Lean sheaf account](sheaf.md).

## Differentiation

Over the [KL theory](p3.md), write $d$ for $i(d)$ when doing ring arithmetic.
A derivative of a map $f:R\to R$ at $x$ is a coefficient $u$ satisfying

$$
\forall d:D.\quad f(x+d)=f(x)+du.
$$

[The proof](../developments/sdg.py) applies KL existence to the infinitesimal
path $d\mapsto f(x+d)$. That $0$ lies in the image of $i$ follows internally
from the square-zero coverage axiom. Evaluating at that witness identifies the
constant term. KL injectivity gives uniqueness. For derivatives $u,v$ of
$f,g$ at $x$, distribute the two affine expansions. The product of the
linear terms vanishes because $d^2=0$. Thus the derivative of $fg$ is
$u g(x)+f(x)v$.

| Theorem | Uses KL | Uses square_zero |
|---|---|---|
| KL_cancel | yes | no |
| derivative_exists | yes | no |
| derivative_unique | yes | no |
| product_rule with two derivative hypotheses | no | yes |

Deleting a dependency invalidates that derivation. In particular the two
conditional formulas in the last row already supply affine expansions.
No converse about logical necessity follows from this table.

## Tangent fibres

For a new object $M$, take $TM=M^D$ with base map $v\mapsto v(0)$.
The fibre over $p$ is the predicate $v(0)=p$ on paths. The
[coordinate presentation](../developments/fans.py) includes an origin in
$D$ over zero and scalar multiplication with $i(ad)=a i(d)$. It names
$W_n=D(n)$ for $n=2,3$. Their projections are jointly monic and internally
cover exactly the tuples with $i(d_j)i(d_k)=0$ for distinct indices.
The presentation explicitly supplies the coordinate maps used below,
including the axes, diagonals, repeated entries, zero insertions,
permutation, simultaneous scaling and $(x,y)\mapsto ax+by$ on $W_2$.
Their projection equations are hypotheses. Their face identities are derived.

The three [gluing assumptions on M](../developments/tangent.py) are these.

* **glue2** gives a local extension along the axes of $D(2)$ for any two
  paths with common base.
* **separate2** says that two extensions agreeing on both axes are equal.
* **glue3** gives a local extension along the three axes of $D(3)$ for any
  triple with common base. No uniqueness in dimension three is required.

These are specific finite instances of microlinearity. The computations
do not establish general microlinearity of an arbitrary object.

Define $v+w=s$ by the existence of $F:W_2\to M$ satisfying

$$
F(d,0)=v(d),\qquad F(0,d)=w(d),\qquad F(d,d)=s(d).
$$

The checker verifies existence for equal bases, uniqueness, and agreement
of all three bases whenever this graph holds. Keeping addition as a graph
avoids postulating a total operation on paths with unrelated bases. The
zero path at the base of $v$ is constant with value $v(0)$, and
$(av)(d)=v(ad)$. The proofs establish identity, inverse, commutativity,
associativity, scalar zero and unit, compatibility with multiplication and
both distributive laws.

For associativity take a local $H:W_3\to M$ extending $v,w,u$. Restriction
to $(x,y,0)$ and $(0,x,y)$ recovers the two intermediate sums by separate2.
Restriction to $(x,x,y)$ and $(x,y,y)$ gives the two outer additions.
Both curves evaluate to $H(d,d,d)$ on the diagonal. The witness $H$ is
eliminated from the conclusion.

## Replay and failure cases

From the pinned checkout run

```sh
set -eu
/usr/bin/python3 -B -m unittest -v test_sdg test_tangent
out=$(mktemp -d)
for m in sdg tangent; do
  python3 -B -m "developments.$m" theory > "$out/$m.json"
  python3 -B -m "developments.$m" book > "$out/$m.book"
  if [ "$m" = sdg ]; then
    targets="KL_cancel derivative_exists derivative_unique product_rule"
  else
    targets="sum_exists sum_unique sum_base sum_zero sum_inverse sum_comm sum_assoc scalar_base scalar_zero scalar_one scalar_assoc scalar_sum scalar_distributes"
  fi
  for k in $targets; do
    python3 -I -S -B theory.py compile "$out/$m.json" "$out/$m.book" --target "$k" > "$out/$k.cert"
    python3 -I -S -B theory.py check "$out/$m.json" "$out/$k.cert"
    python3 -I -S -B theory.py core "$out/$m.json" "$out/$k.cert" > "$out/$k.core"
    python3 -I -S -B toposproof.py check "$out/$k.core" > "$out/$k.result"
  done
done
```

The [calculus tests](../test_sdg.py) and [path tests](../test_tangent.py)
compare the exact indexed conclusions. In particular sum_assoc concludes
$x=y$ from four sums $v+w=s$, $w+u=t$, $s+u=x$ and $v+t=y$.
Removing glue3, separate2 or one required coordinate equation rejects its
certificate. Publishing sum_exists without its base condition also fails.
The trust boundary is [the same as for P3](p3.md). The geometry of metrics,
curvature and field laws has separate acceptance tests.
