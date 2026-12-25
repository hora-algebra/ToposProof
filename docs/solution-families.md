# Families of Einstein solutions on a fixed chart

[Milestones G4 and G5](../NEXT.md#general-relativity) · [Causal conditions](causal-conditions.md) · [Dual-number vacua](dual-vacuum.md) · [Earlier smooth comparison](classical-solutions.md)

A single map into the solution object can describe a family. To see what this requires, let $X$ be a parameter object and $V$ the coordinate space. A metric on $X\times V$ must be differentiated in the $V$ directions. An infinitesimal step in $X$ would measure the variation of the family itself.

## A · The solution object

Fix a model of the signature in an elementary topos. Use a coordinate object $V=R^J$ with a summation operation $s$ and axes $e$. The four-coordinate application takes $J$ to be the constant object on four elements. The operations $s,e$ stay fixed. The coordinate laws appear in the predicate.

| Variable | Fields on $V$ | Role |
|---|---|---|
| $d$ | Cosmological term $\Lambda$, coupling $\kappa$, source $S$ | Prescribed data |
| $m$ | Metric matrix $g$, timelike observer $u$ | Unknown fields |
| $a$ | Pairing $B$, connection coefficients $F$, curvature $C$, Ricci tensor $A$, scalar curvature $z$ | Auxiliary fields |

The [internal formula](../developments/families.py) is $\mathrm{Solves}(d,m)\equiv\exists a\,.\,\mathrm{Full}(d,m,a)$. Its [geometric conditions](../developments/realization.py) require the coordinate laws, a perfect metric and its pairing, a torsion-free metric connection, the curvature measured by infinitesimal transport, and both contractions. The remaining clauses require local Lorentz frames, a timelike observer, bilinearity of the source and the equation

$$
A + (\Lambda-\tfrac12 z) B = \kappa S .
$$

[ChartProblem](../gravity/ChartProblem.lean) takes the support of this predicate in the product of data and unknown fields. Write $\pi$ and $q$ for its projections. For every stage $U$, a pair of arrows $d,m$ at $U$ satisfies the formula exactly when there is a unique $w:U\to\mathrm{Sol}$ with $\pi w=d$ and $qw=m$. Uniqueness here concerns the factorization of the given pair. The result allows multiple solutions for the same prescribed data, or none.

[Substitution](../metatheory/Families.lean) identifies the truth value after every change of stage. [Base change](../metatheory/BaseChange.lean) proves the pullback property over a map into the data. [Descent](../metatheory/Gluing.lean) gives a unique solution over $U$ from a solution over an epi $U'\to U$ whose fields agree on all common refinements.

### Why the auxiliary fields descend

The internal proof `determined_auxiliary` compares two realizations of the same metric. Equality of the pairing gives equality of the connections by the Levi-Civita law. Their displaced values then agree. The square measurement determines curvature, and the two contraction laws determine $A$ and $z$. The [link to the solution predicate](../gravity/family_replay.py) checks equality of the two formulas in the Lean kernel.

An existential assertion in a topos can have only local witnesses. Here [unique description](../metatheory/Functional.lean) gives a section $a$ over the whole stage because the relation is single valued after every further pullback. For every $k:W\to U$, every realization over the pulled-back data and fields equals $a\circ k$. There is no corresponding claim of a canonical Lorentz frame.

The proof uses the commutative ring laws, a chosen half satisfying $2\cdot\tfrac12=1$, the [Kock–Lawvere law](../developments/sdg.py) and a map $i:D\to R$ whose image is precisely the square-zero elements internally. The three description schemas in the proof book are discharged by the [topos theorem for functional relations](../metatheory/Description.lean). These uses of unique description require no rule for choosing arbitrary local witnesses.

### What changes of coordinates preserve

At two chart points take [geometric data](../gravity/Overlap.lean) on both sides and mutually inverse linear maps $P,Q$ between the tangent coordinates. Assume that $P$ pulls the second pairing and source back to the first and that both scalar parameters agree. For each pair of directions assume compatible [infinitesimal squares](../developments/square_change.py). Locally there must be mixed corrections on both sides and a family of linear maps at the far corner, reducing to $P$ at zero, that carries both orders of transport for every initial vector.

Comparison of the two orders gives $C'(Pv,Pw,Pr)=P C(v,w,r)$. [Transporting the frame and its dual](../developments/transition.py) gives the Ricci and scalar comparisons. For $\mathcal E=A+(\Lambda-z/2)B-\kappa S$ the [overlap theorem](../developments/overlap.py) concludes

$$
\mathcal E'(Pv,Pw)=\mathcal E(v,w).
$$

Neither side is assumed to satisfy the field equation. The proof is conditional on transport compatibility. Verifying this condition for a particular atlas remains an obligation for that application.

## B · Relative fields in smooth sheaves

Take $V=R^4$ in the [smooth model](smooth-model.md). For every sheaf $X$ and $d:X\to\mathrm{Data}$, [evaluation](../comparison/Fibre.lean) turns the field objects into fields on $X\times V$. The [relative comparison](../comparison/RelativeSolutions.lean) gives a bijection

$$
\{w:X\to\mathrm{Sol}\mid\pi w=d\}
\ \simeq\
\{(g,u)\text{ on }X\times V\mid \mathrm{Solves}_{/X}(d,g,u)\}.
$$

The right side has explicit conditions on the fields. [Vertical transport](../comparison/SpacetimeShift.lean) advances $(x,v)$ to $(x,v+i(h)b)$ and proves that the first coordinate is unchanged. This step appears both in preservation of the pairing and in the connection on the far edge. The [field equation](../comparison/RelativeEquation.lean) is tested on both vector arguments after every pullback, at every stage.

[The application](../comparison/relative_replay.py) supplies the coordinate-system and uniqueness proofs from the checked certificates. Pullback by $f:Y\to X$ corresponds to precomposition by $f\times\mathrm{id}_V$. Compatible solutions over an epi glue uniquely. The auxiliary fields commute with pullback. The example `vacuum_on_product` applies the comparison to any map $X\to D$.

## Scope

The proof language supplies the field formula, uniqueness and the residual comparison. Lean supplies the categorical constructions, the smooth sheaf interpretation and the external bijection via `Equiv.ofBijective`. A fixed chart, its coordinates and a chosen observer are part of this comparison. [Smooth families and first variations](smooth-families.md) treat ordinary parameters, changes of spacetime coordinates and the linearized equation on this chart. Parameterized atlases and a gauge quotient require further work.

## Reproduction

At [c39aa70](https://github.com/hora-algebra/ToposProof/commit/c39aa705d7c385d62cc74681cdfed7a872169b6d), use CPython 3.13.5, Lean 4.37.0-rc1 and the dependencies in `lake-manifest.json`. Run from the repository root.

```sh
lake exe cache get
python3 -I -S -B gravity/family_replay.py --with-relative --with-overlap --jobs 2
python3 -B -m unittest -q
```

| Proof book | TPW/1 packets | Bytes before sharing | Plan SHA-256 |
|---|---:|---:|---|
| FlatFamily | 64 | 489,194 | `ba7a4f4221c7e8e6f0ba1a9ecf9f16cb3307885a4785bb5444a2bb14cad1acd8` |
| Overlap | 47 | 747,733 | `a397d8bb45f0d1ebeae520756ebd313e404efbf764f692bc959b6fa344cc47e1` |
| Families | 238 | 1,963,017 | `7a6ab37623653452fe150181cab1a5f7702f51ff1c3f5e525281a35a19249da8` |

The source audit covered 356 modules, 9,972 declarations, 3,021 public theorems and 10 compiler tag readers. It permits `propext`, `Classical.choice` and `Quot.sound` in Lean. It rejected a test axiom and an unsafe declaration. The Python suite passed 150 tests.

The [selected replay output](solution-families-replay.txt) records all 22 successful targets and applications. The linker reused 42 packets after checking their statements and bytes. The final comparison rejected three changes in the affected proofs. Replacing a displaced connection by its initial value failed in `displaced_step`. Replacing the factor $1/2$ by $1$ failed in `equation_iff`. Testing the first axis in place of the supplied observer failed in `realizes_iff`.
