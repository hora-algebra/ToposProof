# Finite representation type and the internal language

[Milestones R4–R6](../NEXT.md#representation-theory) · [Formulas as object-language terms](finite-dimension.md) · [The first comparison](comparison-rep.md) · [Models](representations.md)

Over an algebraically closed field a finite connected quiver has finitely many indecomposable representations exactly when it is a Dynkin diagram. Which part of this can one see inside the topos, where isomorphism and finiteness are themselves local assertions? This page fixes the formulas, tests a candidate and proves a criterion.

## Conventions

* $K$ is an ordinary field. $C$ is a small category and the topos is $\mathbf{PSh}(C)$ with the constant field. For a quiver $Q$ take $C=FQ$. An edge $i\to j$ acts **from** the fibre at $j$ **to** the fibre at $i$.
* A statement at stage $i$ is tested on the representable at $i$. An existential statement holds at $i$ when there is a witness over $i$ itself, since the only covering sieve is the maximal one. Universal statements and implications look along every arrow into $i$. [Pointwise](../representation/Pointwise.lean) proves these rules for the interpretation of the core language.
* $A/i$ denotes the restriction of a space $A$ to the slice $C/i$, the category of arrows into $i$.
* Vertexwise finite-dimensional means that every fibre is finite-dimensional. This is a condition from outside.

All proofs below work for an arbitrary field unless a hypothesis is written. Fields, quivers and fibres are types in `Type 0`.

## A · The formulas

[FiniteSyntax](../representation/FiniteSyntax.lean) writes them as typed formulas of the core language. The dimension $n$ and the number of classes $n$ are external numbers, so there is one formula for each $n$.

| Formula | In words | Interpretation in $\mathbf{PSh}(C)$ |
|---|---|---|
| `finiteFree n` | $\exists v\in V^n\ \forall x\in V\ \exists! a\in R^n.\ x=\sum a_kv_k$ | All fibres have dimension $n$ and all restrictions are bijective. Equivalently $V/i\cong K^n$ for every $i$. [Proof](../representation/FreeFormula.lean) |
| `isomorphic` | $\exists f:V\to W\ \exists h:W\to V$ with $f$ linear, $hf=1$ and $fh=1$ | $V/i\cong W/i$ for every $i$. [Proof](../representation/IsoFormula.lean) |
| `primitive` | Every linear $e:V\to V$ with $e^2=e$ is $0$ or $1$ | For every $i$, the only idempotent endomorphisms of $V/i$ are $0$ and $1$. [Proof](../representation/PrimitiveFormula.lean) |
| `nonzero` | $\neg\forall x\in V.\ x=0$ | Into every $i$ there is an arrow $j\to i$ with $V(j)\neq0$. |
| `indecomposable` | `nonzero` and `primitive` | Both conditions |
| `finiteType n` | $\exists c\in U^n\ \forall x\in U.\ \mathrm{prim}(x)\Rightarrow\bigvee_k x\cong c_k$ | See below |

For a space with `finiteFree n` over a nonempty $C$, `indecomposable` holds exactly when $n=1$.

**Splitting an idempotent uses no choice.** The kernel and the fixed part of $e$ are given by formulas, and $v=(v-ev)+ev$. Passing from a decomposition back to the projection uses unique description. [The table of principles](finite-dimension.md) lists the axioms of each object-language proof.

**The comparison map.** A global isomorphism gives a global point of the predicate "$f$ is linear with inverse $h$", hence validity of `isomorphic`. [`globalEquiv`](../representation/IsoFormula.lean) is a bijection between global isomorphisms $V\cong W$ and global witnesses. `stageEquiv` is the corresponding bijection between isomorphisms $V/i\cong W/i$ and witnesses at $i$. `comparison_stage` and `stage_restrict` say that restricting a witness is restricting the isomorphism. Over a slice, or any category with a terminal object, internal and global isomorphism coincide.

**The universe.** The formula `finiteType n` quantifies over a sort $U$ of codes. [MatrixCodes](../representation/MatrixCodes.lean) declares one. A code at stage $i$ consists of a dimension for each arrow into $i$ and a matrix for each arrow between them, with the functor laws. It is a strict presheaf in `Type 0` and names every vertexwise finite-dimensional space over the slice. [The relations](../representation/CodeMeaning.lean) $\cong$ and prim on codes are the formulas `isomorphic` and `primitive`, evaluated in the topos over the current stage. [`internallyFiniteType_codes`](../representation/MatrixCodes.lean) proves that any other complete family of codes for vertexwise finite-dimensional spaces gives the same answer.

### The candidate

> $\mathbf{PSh}(C)$ is **internally of finite type** if `finiteType n` holds for some $n$ in the universe of vertexwise finite-dimensional spaces.

Unwound, there is one $n$ such that for each stage $i$ there are $n$ vertexwise finite-dimensional spaces $c_1,\dots,c_n$ on $C/i$ with the following property. For every $j\to i$, every vertexwise finite-dimensional space on $C/j$ satisfying `primitive` is isomorphic to the restriction of some $c_k$.

* **Ranks vary inside the quantifier.** A code carries a dimension for every arrow into the stage. The bound $n$ counts classes and does not bound a dimension.
* **Equivalence is tested over the slice.** Two spaces that become isomorphic over every stage are counted once.
* **The zero space counts.** The candidate uses `primitive` in place of `indecomposable`. The formula `nonzero` is tested after every restriction, so [it fails for $K\to0$ and holds for $0\to K$](../representation/FormulaTests.lean). With `primitive` alone both representations are counted, together with the zero space.
* **Restricting $U$ to locally finite free spaces makes the condition empty.** [For every $C$ there are at most two classes](../representation/LocalFreeCollapse.lean), the zero space and the constant line.

**Limits.** The interpretation is for presheaf toposes on small categories in `Type 0` with a constant field. The bound $n$ is one external number for all stages. The core language has no dependent types, so decoding a code into a space takes place outside the formula. The two relations on $U$ are symbols of the signature whose interpretation is the one described above.

## B · Three separating examples

**One arrow.** Write the representation as $X\to Y$. The stage at $Y$ is a point. The stage at $X$ sees the arrow. For $K\to0$ and for $0\to K$ the formula `finiteFree n` fails for **every** $n$, although both are vertexwise finite-dimensional. At the stage of $Y$ it holds for one $n$ and at the stage of $X$ it holds for none. The two vertices do not form a cover that repairs this. [`points_not_cover`](../representation/ArrowNotFree.lean) shows that $0:K\to K$ is free of rank one at each vertex and free of no rank in the topos.

**Trivial and sign representations of $C_2$.** The formula `isomorphic` holds for two representations of a group exactly when the underlying vector spaces are isomorphic. The slice over the unique object is the regular cover. For the trivial and the sign representation over $\mathbb C$ [the formula holds](../representation/SignLocal.lean), while there is neither a global witness nor a global isomorphism. Over a field $K$ a global isomorphism exists exactly when $2=0$ in $K$.

**Two parallel arrows.** Let $P_\lambda$ be the pair $(1,\lambda):K\rightrightarrows K$. [PencilLocal](../representation/PencilLocal.lean) proves

$$
P_\lambda\cong P_\mu\ \text{globally}\iff\lambda=\mu,\qquad
P_\lambda\cong P_\mu\ \text{internally}\iff(\lambda=0\Leftrightarrow\mu=0).
$$

Over the slice the two copies of the target can be rescaled independently. So $(1,2)$ separates the two notions over $\mathbb C$, and $(0,1)$ fails both. The infinite family has two internal classes.

## C · Finite representation type

External finite type means that the set $\mathcal I_K(Q)$ of global isomorphism classes of vertexwise finite-dimensional indecomposables is finite, as in [the first comparison](comparison-rep.md#three-classes-and-an-infinite-family). The [quivers used here](../representation/LineQuiver.lean) are the lines with an arbitrary orientation of each edge and the cycles obtained by joining the two ends of a line with one more edge. Loops and pairs of parallel edges are cycles.

### The candidate against external finite type

| Quiver | Internally of finite type | Externally of finite type | |
|---|:---:|:---:|---|
| One arrow | yes | yes | Agreement |
| Two parallel arrows | **yes** | **no** | [Counterexample](../representation/ParallelCandidate.lean) |
| Loop | no | no | [Agreement](../representation/LoopCandidate.lean) |
| $A_3$, all four orientations | yes | yes | [Agreement](../representation/TreeCandidate.lean) |
| Line of any length and orientation | yes | yes | Agreement |
| Cycle with edges in both directions | **yes** | **no** | Counterexample |
| Directed cycle | no | no | Agreement |

[CandidateSummary](../representation/CandidateSummary.lean) states the rows for every field as `candidate_arrow`, `candidate_parallel`, `candidate_loop`, `candidate_three`, `candidate_line` and `candidate_cycle`.

The slice over a vertex is the tree of paths into it. For two parallel arrows this tree has three nodes and looks like $A_3$, so there are finitely many classes at each stage. The scalar that distinguishes the global representations is invisible there. For a loop the tree is an infinite chain, and the intervals from its root give infinitely many classes. On cycles the candidate detects exactly the directed ones. If any two vertices are joined by at most one path, external finite type implies the candidate.

**The scalar lost by the candidate is a failure of a global choice.** This suggests asking for the passage from internal to global isomorphism directly.

### A criterion for valence at most two

> **From local to global.** Every space with an internal basis of $n$ elements, for any $n$, is globally isomorphic to $K^n$.

The hypothesis is the formula `finiteFree n`. The conclusion is a global isomorphism. [Equivalently](../representation/LocalGlobal.lean), any two spaces satisfying `finiteFree n` are globally isomorphic. Internally they always are, since both are locally $K^n$. This is a different condition from the candidate of section A.

**Theorem.** Let $Q$ be a finite connected quiver with at most two edge ends at each vertex, where a loop has two ends. For every field $K$,

$$
\mathcal I_K(Q)\ \text{is finite}\iff \mathbf{PSh}(FQ)\ \text{passes from local to global for finite free spaces.}
$$

The proof has three independent parts.

1. [Such quivers are lines and cycles](../representation/ValenceTwo.lean).
2. On a line every indecomposable representation is isomorphic to one with fibres $K$ on a set of vertices, zero elsewhere, and identities between them. [The argument](../representation/LineFlags.lean) moves a flag of subspaces along the line and makes no finiteness assumption. [There are finitely many such sets](../representation/LineFinite.lean). A basis at one end can be transported along the line.
3. On a cycle put $K^m$ at each vertex, the identity on all edges but one, and a nilpotent Jordan block on the last edge. [These are indecomposable](../representation/CycleInfinite.lean) for all $m\ge1$. With an invertible unipotent $2\times2$ block on the last edge [the space is internally free of rank two](../representation/Monodromy.lean) and globally different from $K^2$.

**Limit.** For a quiver with finitely many edges the criterion says exactly that the underlying graph has no cycle, and external finite type always implies it. The converse in the theorem rests on the classification into lines and cycles. In this family the quivers of finite type are the lines, so only type $A$ occurs. The converse fails beyond valence two. [A star with four edges](../representation/TreeLimit.lean), with any orientation, satisfies the criterion and has infinitely many classes over every field.

### A criterion for every finite quiver

The internally constant line $K$ already carries the preceding criterion. For a quiver with finitely many edges [its self-extensions all split globally exactly when finite free spaces pass from local to global](../representation/SplittingCriterion.lean). Asking the same of every indecomposable space detects finite type in general.

Three formulas enter, all interpreted in the topos. [SplittingFormula](../representation/SplittingFormula.lean) writes them for a map $p:E\to V$.

| Formula | In words | Interpretation |
|---|---|---|
| `shortExact` | $0\to V\to E\to V\to0$ is exact | Exactness at every vertex |
| `sectionOf` | $s:V\to E$ is linear and $ps=1$ | A global point is a global section |
| `splits` | $\exists s$ with `sectionOf` | $p$ has a section over every slice $C/i$ |

**Theorem.** Let $Q$ be a quiver with finitely many vertices and $K$ any field. The following are equivalent.

1. $\mathcal I_K(Q)$ is finite.
2. For every vertexwise finite-dimensional indecomposable $V$ in the topos and every $V\to E\to V$ satisfying `shortExact`, the formula `sectionOf` has a **global witness**.
3. There are finitely many edges between any two vertices, and $q(d)=\sum_i d_i^2-\sum_{i\to j}d_id_j$ is positive for every nonzero $d\in\mathbb N^{Q}$.

The equivalence of 1 and 2 is [`finite_iff_internal_splits`](../representation/SplittingCriterion.lean). The equivalence of 1 and 3 is [`finite_iff_tits`](../representation/TitsFinite.lean). The quiver need not be connected. Neither the statements nor the proofs mention a list of diagrams.

**The witness has to be global.** For a space with an internal basis the formula `splits` always holds, while on every cycle some self-extension of $K$ has no global section. For the star with four edges whose maps go from the leaves into the centre, `splits` holds for **every** self-extension of every indecomposable space, and the type is infinite. See `cycle_block` and `star_splits_locally`.

**Finite type implies splitting.** [Suppose $B$ is a brick](../representation/FiniteRigid.lean), so that its nonzero endomorphisms are invertible, with a nonsplit self-extension $\xi$. Put $B^n$ at each vertex, with the original arrows on the diagonal and $\xi$ just above it. This is indecomposable for every $n\ge1$, so there are infinitely many classes. An indecomposable that is not a brick contains, by descent on dimension, a brick with a nonsplit self-extension.

**Splitting implies finite type.** Morphisms and extensions from $V$ to $W$ are the kernel and cokernel of a [two-term complex](../representation/SelfExtension.lean). The difference of their dimensions depends only on the dimension vectors. For $V=W$ of dimension $d$ it is $q(d)$. Among the representations of dimension $d\neq0$ take one with the [smallest endomorphism algebra](../representation/MinimalEnd.lean). Its summands have no extensions between each other, and by assumption no self-extensions. Hence $q(d)>0$. [Then $q$ takes the value $1$ only finitely often](../representation/TitsForm.lean). [Every indecomposable has $q=1$, and its dimension vector determines it](../representation/RigidFinite.lean).

**Consequence.** In finite type the dimension vector is a bijection from $\mathcal I_K(Q)$ to $\{d\in\mathbb N^Q\mid q(d)=1\}$. The number of classes depends neither on the field nor on the orientation. See `roots_bijective` and `SameGraph.card` in [TitsFinite](../representation/TitsFinite.lean). [A check by enumeration](../representation/RootCounts.lean) gives $3$, $6$ and $12$ classes for $A_2$, $A_3$ and $D_4$.

### Where the Dynkin diagrams come from

For a connected quiver, condition 3 is a statement about its underlying graph. [Two test vectors](../representation/DynkinClassify.lean) show that a connected graph with positive form is a path or a tree with three arms. Let $a,b,c$ be the numbers of vertices of the arms, each counted with the centre. [Three further vectors](../representation/DynkinShapes.lean), the null vectors of the extended $E_6$, $E_7$ and $E_8$ diagrams, force $\frac1a+\frac1b+\frac1c>1$. Completing squares along the arms gives the converse. These are the diagrams $A_n$, $D_n$, $E_6$, $E_7$, $E_8$. [The comparison with mathlib's Cartan matrices](../representation/Dynkin.lean) fixes the names.

**Theorem.** For a nonempty finite connected quiver and any field, self-extensions of vertexwise finite-dimensional indecomposables all have global witnesses if and only if the underlying graph is one of these diagrams. Finite representation type is equivalent to the same condition.

[Gabriel](../representation/Gabriel.lean) states both as `splits_iff_dynkin` and `finite_iff_dynkin`. The second is Gabriel's theorem. The list is an output of the combinatorial step. It does not occur in the criterion or in its comparison with finite type.

### What the internal language cannot see

A closed formula is tested stage by stage, and a stage $i$ sees only the slice $C/i$. Let $F:D\to C$ be a functor for which every arrow into $F(i)$ has a unique lift to an arrow into $i$. Then $F$ identifies the slices, and if it is also surjective on objects, $D$ and $C$ validate the same closed formulas over constant sorts. Hence no condition that depends only on these truth values can separate them.

Take the quiver of type $A_3$ with both edges into the middle vertex. It covers the pair of parallel arrows by identifying the two outer vertices. The first has six classes of indecomposables, the second infinitely many.

**Theorem.** Fix a field $K$. No set $\Phi$ of closed formulas in the operations of the constant field has the property that, for every finite connected quiver $Q$ with at most two edge ends at each vertex, all formulas of $\Phi$ hold in $\mathbf{PSh}(FQ)$ if and only if $\mathcal I_K(Q)$ is finite.

[LocalLanguage](../representation/LocalLanguage.lean) proves this as `no_internal_criterion`. The formulas may quantify over $K$, over the constant natural numbers and over all higher types built from them, including subspaces of $K^n$. The proof builds a relation between the interpretations at every type and shows that it is a bijection. The theorem does not concern formulas with further constants or sorts, such as the declared universe of codes, formulas about a given space, or conditions that require global witnesses or quantify externally over objects of the topos. The criterion above is of the last kind. The candidate over the declared universe is a separate matter, and [it already fails on the pair of parallel arrows](#the-candidate-against-external-finite-type).

**Limits.** Exactness and splitting are formulas of the internal language. The condition as a whole is external. It quantifies over global objects, and it uses vertexwise finite dimension, indecomposability and a global witness. [No set of closed formulas over the constant field could replace it.](#what-the-internal-language-cannot-see) The criterion tests the same indecomposables whose classes are counted, so it characterizes finite type structurally and gives no decision procedure. The toposes are presheaves on free categories of quivers with finitely many vertices. That hypothesis is needed, since on infinitely many vertices without edges every self-extension splits. The homological argument, with the Tits form, is [classical](related-work.md#topos-theoretic-representation-theory) in the representation theory of quivers.

## Reproduction

At commit `045ea60b96a57ffa6f112b53863c1f48ef5b5f0e`, with Lean 4.37.0-rc1, Python 3.11 or later and the dependencies in `lake-manifest.json`, run from the repository root

```sh
lake exe cache get
python3 -I -S -B representation/check.py --mutations --bridge --jobs 2
python3 -B -m unittest -q test_finite
```

The run in an empty build directory compiled 67 modules of this track and the metatheory. The 260 printed dependency lists contain only `propext`, `Classical.choice` and `Quot.sound`. [Fifteen altered statements](../representation/mutations.py) were rejected, each in its own proof. Among them are local isomorphism replaced by global isomorphism, rank $n=1$ by $n\le1$, a cycle in place of a line, and a local section in place of a global one. The complement certificate of R1 was replayed in the shear model. The Python tests compare the formulas with their object-language versions and check the axiom lists of [the splitting proofs](finite-dimension.md).

[`release/second.py`](../release/second.py) compares kind, statement digest and axioms of every public declaration with [stored tables](../release/second). The tables detect later changes of a statement. They do not certify that it expresses the intended mathematics.
