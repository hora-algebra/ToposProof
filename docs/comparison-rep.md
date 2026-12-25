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

## Three classes and an infinite family

R3, second test · 4 points at [54730b9](https://github.com/hora-algebra/ToposProof/tree/54730b9671c4aa894ad126f4f10ff254ce3ad55a).

At each vertex take a finite-dimensional space over $\mathbb C$. Write
$\mathcal I(Q)$ for the external set of isomorphism classes of
indecomposables in the category of interpretations with this restriction.
The [Lean construction](../representation/Classes.lean) uses a quotient in
`Type 1`. The two vertices have arrows in the same direction, with the
opposite-quiver convention above. Lean constructs

$$
\mathcal I(\text{one arrow})\simeq \mathrm{Fin}(3),
\qquad \mathbb C\hookrightarrow\mathcal I(\text{two arrows}).
$$

* **Meaning of indecomposable.** [Biprod](../representation/Biprod.lean)
  verifies the product and coproduct universal properties of vertexwise
  sums. We use mathlib's `CategoryTheory.Indecomposable`, which requires a
  nonzero object and a zero summand in every binary biproduct decomposition.
  [Decomposition](../representation/Decomposition.lean) obtains the inverse
  to the sum of kernel and fixed subdiagrams from the common
  [R1 certificate](../certificates/split.tpw). This gives the criterion
  that every idempotent must be zero or the identity. The converse uses
  the projection onto a summand.
* **One arrow.** The [three representatives](../representation/Standard.lean)
  are $K\to0$, $0\to K$ and $K\xrightarrow{1}K$. Their vertex supports
  distinguish them. Given a nonzero $f:X\to Y$, choose $x$ with $fx\ne0$
  and a linear functional $\phi$ with $\phi(fx)=1$. The pair $(x,fx)$
  includes the identity diagram and $(\phi f,\phi)$ retracts it. For a
  zero arrow, use a nonzero vector at a live vertex. In an indecomposable
  object these retracts are isomorphisms. The
  [classification](../representation/Classification.lean) works for any
  field and even drops the finite-dimensional hypothesis. Choosing the
  functional uses external linear algebra.
* **Parallel pair.** The [pencil](../representation/Pencil.lean) has maps
  $1,a:K\to K$. Commutativity for the first arrow identifies the two
  scalar endomorphisms, so idempotence forces both to be zero or both one.
  An isomorphism to $(1,b)$ has a nonzero scalar $s$ satisfying $as=bs$.
  This proves an injection and does not classify the whole two-arrow quiver.
* **Back on models.** [Transfer](../representation/Transfer.lean) transports
  biproducts, zero objects and indecomposability along an equivalence.
  [Comparison](../representation/Comparison.lean) proves the tests using
  categorical isomorphisms of the models themselves.

The isomorphisms here are global. Neither the quotient nor the
classification is an internal theorem about the space of all
representations. The [internal ADE question](../MILESTONES.md#beyond-the-first-release)
is taken up in [the second programme](finite-type.md#c--finite-representation-type).

## The nonsplit extension

[Extension](../representation/Extension.lean) packages the [shear sequence](representations.md#a-projection-that-exists-internally)
as a `ShortComplex` in mathlib's abelian category `Rep ℂ (Multiplicative ℤ)`.
Forgetting the action gives an explicit splitting. The faithful functor
preserves homology, so it reflects exactness. Injectivity and surjectivity
supply the endpoint conditions. `short_exact` and `no_splitting` verify
a nonsplit short exact sequence. The inverse equivalence sends the middle
term to the R2 model and sends the maps to the first-axis inclusion and
second coordinate. Full faithfulness excludes a global section and
retraction in the model category too.

### Reproduce the comparison

Use the preceding caches, then run

```sh
lake exe cache get Mathlib.Algebra.Module.Submodule.EqLocus \
  Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts \
  Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts \
  Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts \
  Mathlib.CategoryTheory.Adjunction.Limits Mathlib.LinearAlgebra.Dual.Lemmas \
  Mathlib.Algebra.Homology.ShortComplex.ModuleCat \
  Mathlib.Algebra.Homology.ShortComplex.ShortExact
python3 -I -S -B representation/check.py
```

The fresh build prints `PASS representation 26 modules`. It checks all three comparisons, including the proofs of
nonexistence. To include the large R1-to-shear replay as well, add
`--bridge` as in [R2](representations.md). The classical host assumptions
are the same as for the two equivalences.
