# Finite representation type and the internal language

[Milestones R4–R6](../NEXT.md#representation-theory) · [Formulas as object-language terms](finite-dimension.md) · [The first comparison](comparison-rep.md) · [Models](representations.md)

Over an algebraically closed field a finite connected quiver has finitely many indecomposable representations exactly when it is a Dynkin diagram. Which part of this can one see inside the topos, where isomorphism and finiteness are themselves local assertions? This page fixes the formulas, tests a candidate and proves a criterion.

## Conventions

* $K$ is an ordinary field. $C$ is a small category and the topos is $\mathbf{PSh}(C)$ with the constant field. For a quiver $Q$ take $C=FQ$. An edge $i\to j$ acts **from** the fibre at $j$ **to** the fibre at $i$.
* A statement at stage $i$ is tested on the representable at $i$. An existential statement holds at $i$ when there is a witness over $i$ itself, since the only covering sieve is the maximal one. Universal statements and implications look along every arrow into $i$. [Pointwise](../representation/Pointwise.lean) proves these rules for the interpretation of the core language.
* $A/i$ denotes the restriction of a space $A$ to the slice $C/i$, the category of arrows into $i$.
* Vertexwise finite-dimensional means that every fibre is finite-dimensional. This is a condition from outside.

All proofs below work for an arbitrary field unless a hypothesis is written.

## A · The formulas

[FiniteSyntax](../representation/FiniteSyntax.lean) writes them as typed formulas of the core language. The dimension $n$ and the number of classes $n$ are external numbers, so there is one formula for each $n$.

| Formula | In words | Interpretation in $\mathbf{PSh}(C)$ |
|---|---|---|
| `finiteFree n` | $\exists v\in V^n\ \forall x\in V\ \exists! a\in R^n.\ x=\sum a_kv_k$ | All fibres have dimension $n$ and all restrictions are bijective. Equivalently $V/i\cong K^n$ for every $i$. [Proof](../representation/FreeFormula.lean) |
| `isomorphic` | $\exists f:V\to W\ \exists h:W\to V$, linear and mutually inverse | $V/i\cong W/i$ for every $i$. [Proof](../representation/IsoFormula.lean) |
| `primitive` | Every linear $e:V\to V$ with $e^2=e$ is $0$ or $1$ | For every $i$, the only idempotent endomorphisms of $V/i$ are $0$ and $1$. [Proof](../representation/PrimitiveFormula.lean) |
| `nonzero` | $\neg\forall x\in V.\ x=0$ | Into every $i$ there is an arrow $j\to i$ with $V(j)\neq0$. |
| `indecomposable` | `nonzero` and `primitive` | Both conditions |
| `finiteType n` | $\exists c\in U^n\ \forall x\in U.\ \mathrm{prim}(x)\Rightarrow\bigvee_k x\cong c_k$ | See below |

For a space with `finiteFree n`, `indecomposable` holds exactly when $n=1$.

**Splitting an idempotent uses no choice.** The kernel and the fixed part of $e$ are given by formulas, and $v=(v-ev)+ev$. Passing from a decomposition back to the projection uses unique description. [The table of principles](finite-dimension.md) lists the axioms of each object-language proof.

**The comparison map.** A global isomorphism gives a global point of the predicate "linear and mutually inverse", hence validity of `isomorphic`. [`globalEquiv`](../representation/IsoFormula.lean) is a bijection between global isomorphisms $V\cong W$ and global witnesses. `stageEquiv` is the corresponding bijection between isomorphisms $V/i\cong W/i$ and witnesses at $i$. `comparison_stage` and `stage_restrict` say that restricting a witness is restricting the isomorphism. Over a slice, or any category with a terminal object, internal and global isomorphism coincide.

**The universe.** The formula `finiteType n` quantifies over a sort $U$ of codes. [MatrixCodes](../representation/MatrixCodes.lean) declares one. A code at stage $i$ consists of a dimension for each arrow into $i$ and a matrix for each arrow between them, with the functor laws. It is a strict presheaf in `Type 0` and names every vertexwise finite-dimensional space over the slice. [The relations](../representation/CodeMeaning.lean) $\cong$ and prim on codes are the formulas `isomorphic` and `primitive`, evaluated in the topos over the current stage. [`internallyFiniteType_codes`](../representation/MatrixCodes.lean) proves that any other complete family of codes for vertexwise finite-dimensional spaces gives the same answer.

### The candidate

> $\mathbf{PSh}(C)$ is **internally of finite type** if `finiteType n` holds for some $n$ in the universe of vertexwise finite-dimensional spaces.

Unwound, there is one $n$ such that for each stage $i$ there are $n$ spaces $c_1,\dots,c_n$ on $C/i$ with the following property. For every $j\to i$, every vertexwise finite-dimensional space on $C/j$ satisfying `primitive` is isomorphic to the restriction of some $c_k$.

* **Ranks vary inside the quantifier.** A code carries a dimension for every arrow into the stage. The bound $n$ counts classes and does not bound a dimension.
* **Equivalence is tested over the slice.** Two spaces that become isomorphic over every stage are counted once.
* **The zero space counts.** The candidate uses `primitive` in place of `indecomposable`. The formula `nonzero` is tested after every restriction, so it would discard $K\to0$ over an arrow. Admitting zero adds one class.
* **Restricting $U$ to locally finite free spaces makes the condition empty.** [For every $C$ there are at most two classes](../representation/LocalFreeCollapse.lean), the zero space and the constant line.

## B · Three separating examples

**One arrow.** Write the representation as $X\to Y$. The stage at $Y$ is a point. The stage at $X$ sees the arrow. For $K\to0$ and for $0\to K$ the formula `finiteFree n` fails for **every** $n$, although both are vertexwise finite-dimensional. At the stage of $Y$ it holds for one $n$ and at the stage of $X$ it holds for none. The two vertices do not form a cover that repairs this. [`points_not_cover`](../representation/ArrowNotFree.lean) shows that $0:K\to K$ is free of rank one at each vertex and free of no rank in the topos.

**Trivial and sign representations of $C_2$.** The formula `isomorphic` holds for two representations of a group exactly when the underlying vector spaces are isomorphic. The slice over the unique object is the regular cover. For the trivial and the sign representation over $\mathbb C$ [the formula holds](../representation/SignLocal.lean), while there is neither a global witness nor a global isomorphism. Over a field $K$ a global isomorphism exists exactly when $2=0$ in $K$.

**Two parallel arrows.** Let $P_\lambda$ be the pair $(1,\lambda):K\rightrightarrows K$. [PencilLocal](../representation/PencilLocal.lean) proves

$$
P_\lambda\cong P_\mu\ \text{globally}\iff\lambda=\mu,\qquad
P_\lambda\cong P_\mu\ \text{internally}\iff(\lambda=0\Leftrightarrow\mu=0).
$$

Over the slice the two copies of the target can be rescaled independently. So $(1,2)$ separates the two notions over $\mathbb C$, and $(0,1)$ fails both. The infinite family has two internal classes.
