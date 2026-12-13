# From internal vector spaces to representations

R3, first test · 4 points at [2cc3da6](https://github.com/hora-algebra/ToposProof/tree/2cc3da6c76493175ed26527f3dc6d8755866e857).

Fix a small ordinary field $K$. Work in the presheaf topos on a small category
$C$, with the constant field presheaf. The [R2 interpretation](representations.md)
verifies the 19 internal laws. Here all carriers, group elements, vertices
and edge types are in Lean's `Type 0`. The categories of models are larger.

## Equivalences

[`internalEquivalence`](../representation/Categories.lean) compares two categories.

* `Internal K C` has as objects operations satisfying the interpreted
  ToposProof formulas. Morphisms preserve addition and scalar multiplication
  as equalities of natural transformations.
* `Linear K C` assigns a vector space to each object and a linear restriction
  to each arrow. Its morphisms are natural families of linear maps.

Constructing the module structures from the laws and interpreting them back
gives natural isomorphisms whose components are identity functions. The
same is true in the other direction. Lean checks functoriality, naturality
of the isomorphisms, their inverses and the triangle equation required by
mathlib's `CategoryTheory.Equivalence`.

| Input category $C$ | Target of the composite equivalence | Witness |
|---|---|---|
| Opposite delooping of a group $G$ | mathlib `Rep K G` with intertwining maps | [groupEquivalence](../representation/GroupEquivalence.lean) |
| Free category on an arbitrary quiver $Q$ | `OppRep K Q` with commuting squares | [quiverEquivalence](../representation/QuiverEquivalence.lean) |

For the group, following $g$ by $h$ gives $gh$ in the chosen site.
Contravariance then gives $\rho(gh)=\rho(g)\circ\rho(h)$, a **left**
action. For the quiver, an edge $i\to j$ gives a linear map $V_j\to V_i$.
The reverse functor iterates those maps along paths. `allPaths` proves
by induction that the construction recovers every restriction. In
particular this works for loops, parallel arrows and paths of length zero.
These are external equivalences of categories for the indicated constant
field, with no finite-dimensional hypothesis.

## Reproduce the equivalences

Use the two cache commands in [R2](representations.md) with its pinned
toolchain and dependencies. Then run

```sh
lake exe cache get Mathlib.CategoryTheory.Equivalence Mathlib.RepresentationTheory.Rep.Basic
python3 -I -S -B representation/check.py
```

At 2cc3da6 this prints `PASS representation 17 modules`. Both equivalence
audits list `propext`, `Classical.choice` and `Quot.sound`. The
external constructions add no object-language axiom. The same run checks
the [failure of the rank-one principle](../representation/LineFailure.lean)
and the [absence of a global projection](../representation/ShearGlobal.lean).
