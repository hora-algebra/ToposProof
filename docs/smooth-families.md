# Smooth families and first variations of Einstein solutions

[Milestone G6](../NEXT.md#g6) · [The solution object](solution-families.md) · [Dual-number vacua](dual-vacuum.md) · [Classical comparison](classical-solutions.md)

The [solution object](solution-families.md) $\mathrm{Sol}$ on the chart $V=\mathbb R^4$ has points at every sheaf $X$. Three choices of $X$ have a meaning in ordinary analysis. The terminal sheaf gives single solutions, an open set $P\subseteq\mathbb R^J$ gives smooth families, and $D=\{\varepsilon\mid\varepsilon^2=0\}$ gives first variations.

Throughout, $\Lambda$, $\kappa$ and $S$ are the prescribed fields, $g$ is a Lorentz metric and $u$ a timelike vector field. The ordinary equation is

$$
\mathrm{Ric}(g)+(\Lambda-\tfrac12\mathrm{Scal}(g))g=\kappa S .
$$

[FamilyClassical](../comparison/FamilyClassical.lean) states it with mathlib's Fréchet derivative, the matrix inverse and the usual formulas for the Christoffel symbols and the curvature. No sheaf occurs in that file's definition of a solution or of a family.

## A · One solution

An arrow $1\to\mathrm{Sol}$ over the data $(\Lambda,\kappa,S)$ is the same thing as a smooth solution on $\mathbb R^4$ with a chosen observer. [FamilyTerminal](../comparison/FamilyTerminal.lean) gives the bijection with the type `SmoothSpacetimes` of [G3](classical-solutions.md).

G3 already had a map from smooth solutions to solutions on plots. The theorems `recovered_same` and `same_unique` compare the two. The G3 metric and observer, evaluated on the straight paths $d\mapsto x+da$ at every generalized point, are the fields of the new arrow, and these values determine the arrow.

[FamilyDiffeo](../comparison/FamilyDiffeo.lean) treats a diffeomorphism $\varphi$ of $\mathbb R^4$. The internal pullback is defined by $\varphi(x+da)=\varphi(x)+db$. It agrees with the Jacobian formulas, and both bijections commute with it when $\Lambda$, $\kappa$ and $S$ are transported too.

### Any smooth four-manifold

G3 concerns an arbitrary smooth four-manifold $M$ without boundary, while $\mathrm{Sol}$ lives on the chart $\mathbb R^4$. A solution on $M$ is recovered from its restrictions to embedded copies of the chart. Let $\varphi:\mathbb R^4\to M$ range over all injective local diffeomorphisms. A **compatible family** assigns to every $\varphi$ an arrow $w_\varphi:1\to\mathrm{Sol}$ over $\varphi^*(\Lambda,\kappa,S)$ such that $w_{\varphi\psi}$ is the pullback of $w_\varphi$ for every such $\psi:\mathbb R^4\to\mathbb R^4$.

**Theorem.** Smooth solutions on $M$ with a chosen observer correspond bijectively to compatible families.

[FamilyManifold](../comparison/FamilyManifold.lean) proves this as `manifoldSolutions`. The pullback along $\psi$ is again defined by $\psi(x+da)=\psi(x)+db$, and [it has the Jacobian description](../comparison/FamilyOpenPull.lean). [Gluing](../comparison/FamilyDescent.lean) uses that two embedded copies meeting at a point contain a common smaller one. On each copy the arrow agrees, on straight paths, with the pullback along $\varphi$ of the G3 solution on $M$ (`manifold_agrees`). As in G3, no Hausdorff or countability condition is assumed. The family and its compatibility are formed in Lean, outside the internal language. For a diffeomorphism $e:N\to M$, transporting a solution to $N$ corresponds to replacing $\varphi$ by $e\varphi$ (`manifold_natural`).

## B · Smooth parameters

Let $P\subseteq\mathbb R^J$ be open, with $J$ finite. A **smooth family** over $P$ is a pair $(g_p,u_p)$, jointly smooth in $(p,v)$, such that for every $p$ the fields $g_p$, $u_p$ solve the ordinary equation with the data at $p$. The equation differentiates in $v$ only.

**Theorem.** Arrows from the sheaf of plots of $P$ into $\mathrm{Sol}$, over given smooth data, correspond bijectively to smooth families over $P$.

[FamilySolutions](../comparison/FamilySolutions.lean) proves this as `arrows`. Two compatibilities accompany it.

* [Changes of parameter.](../comparison/FamilyReparam.lean) A smooth map $P'\to P$ acts by precomposition on arrows and by reindexing on families. Every sheaf map between the parameter sheaves comes from such a map.
* [Changes of spacetime coordinates.](../comparison/FamilyShear.lean) The diffeomorphism may depend smoothly on $p$. The pullback of an arrow exists, is unique, and corresponds to the ordinary pullback of the family.

The metrics $p\cdot\operatorname{diag}(-1,1,1,1)$ for $p>0$ give [a nonconstant example](../comparison/FamilyExample.lean).

## C · First variations

Every field on $D\times\mathbb R^4$ is $a+\varepsilon b$ for unique smooth functions $a,b$ on $\mathbb R^4$. For bilinear $S$ the data over $D$ are $(\Lambda+\varepsilon\Lambda',\kappa+\varepsilon\kappa',S+\varepsilon S')$ in exactly one way. Data that admit a solution are of this form. Likewise the unknown fields are $g+\varepsilon h$ and $u+\varepsilon w$. **All prescribed fields may vary.** Here $S'$ varies the covariant components $S_{ij}$. Put

$$
\begin{aligned}
(g^{-1})'&=-g^{-1}hg^{-1},\\
\mathrm{Scal}'&=\operatorname{tr}\bigl((g^{-1})'\,\mathrm{Ric}\bigr)+\operatorname{tr}\bigl(g^{-1}\mathrm{Ric}'\bigr),
\end{aligned}
$$

with $\Gamma'$ the derivative of the Christoffel formula, equal to $\frac12g^{-1}(\nabla h+\nabla h-\nabla h)$, and $\mathrm{Ric}'$ the trace of $\partial\Gamma'-\partial\Gamma'+\Gamma'\Gamma+\Gamma\Gamma'-\Gamma'\Gamma-\Gamma\Gamma'$. [VariationLinear](../comparison/VariationLinear.lean) writes these as ordinary expressions, without dual numbers.

**Theorem.** Arrows $D\to\mathrm{Sol}$ over given data correspond bijectively to quadruples $(g,h,u,w)$ such that $(g,u)$ solves the background equation, $h$ is symmetric and

$$
\mathrm{Ric}'+(\Lambda-\tfrac12\mathrm{Scal})h+(\Lambda'-\tfrac12\mathrm{Scal}')g=\kappa S'+\kappa'S .
$$

This is `arrows` in [VariationSolutions](../comparison/VariationSolutions.lean).

* **The formulas are derivatives.** Along a smooth curve of metrics the derivative of the Einstein expression is the left side above. [VariationCurve](../comparison/VariationCurve.lean) proves this with mathlib's `HasDerivAt`.
* **The observer is free.** The condition $g(u,u)<0$ is open, so $w$ satisfies no equation. The observer is timelike and is not normalized. The signature condition also involves $g$ only.
* **Ordinary points forget the variation.** Over a point $1\to D$ only $(g,u)$ remains.

### Gauge

A vector field $\xi$ moves $(\varepsilon,x)$ to $(\varepsilon,x+\varepsilon\xi(x))$. [Pullback along this map](../comparison/VariationGauge.lean) sends $h$ to $h+\mathcal L_\xi g$ and $w$ to $w+[\xi,u]$. [The prescribed fields pull back in the same way](../comparison/VariationData.lean), so $\Lambda',\kappa',S'$ also move by $\mathcal L_\xi$. First variations go to first variations. In vacuum with constant $\Lambda$ the data do not change. **No quotient is taken.** Two first variations related by $\xi$ are different arrows.

The family $(1+\varepsilon)\eta$ with observer $(1-\varepsilon/2)\partial_0$ has $h=\eta$. [It solves the linearized vacuum equation at flat $\eta$](../comparison/VariationDilation.lean). It is nonzero, it agrees with the constant family at every ordinary point, and $\eta=\mathcal L_\xi\eta$ for $\xi=x/2$. So it is a gauge variation, distinct from zero as an arrow.

## Hypotheses

The library theorems take two explicit hypotheses. `Jet.Certified` consists of the six chart laws and `Checked` of the coordinate system and the uniqueness of the auxiliary fields. Each states that a fixed closed formula holds in the smooth model. The replay scripts discharge them from the same certificates as [G3](classical-solutions.md#reproduction) and [G5](solution-families.md#reproduction).

## Limits

* The solution object lives on the chart $\mathbb R^4$. A solution on a manifold is a compatible family of its global points. No single object of solutions on $M$ is constructed.
* In B and C the spacetime is $\mathbb R^4$.
* Parameters are open subsets of $\mathbb R^J$. Solutions glue over covers of a parameter sheaf by [the earlier theorem](solution-families.md#b--relative-fields-in-smooth-sheaves). A statement for parameter manifolds is not included.
* In B and C coordinate changes are diffeomorphisms of the whole chart. In A they are diffeomorphisms between arbitrary smooth four-manifolds.
* First variations are formal. Tangents to curves of solutions are first variations. The converse is not claimed.
* The quotient by time orientation in G3 and the quotient of first variations by gauge are not treated for families.

## Reproduction

At commit `32d991a368330aa440db951ec3aec5199d7b819c`, with Lean 4.37.0-rc1, Python 3.11 or later and the dependencies in `lake-manifest.json`, run from the repository root

```sh
lake exe cache get
python3 -I -S -B release/second.py --replay --jobs 2
```

The command compiles all four tracks once in an empty directory. The recorded run audited 479 modules with 15,605 declarations, of which 5,143 are public theorems. It matched 8,638 stored contracts of the first programme and 2,675 of the second, interpreted the `Patch`, `FlatFamily` and `Families` certificates, and applied them to 14 results on families and 7 on first variations. Lean's axioms are `propext`, `Classical.choice` and `Quot.sound`. Thirteen altered statements of this page were rejected inside their own proofs. Among them are an equation required at some parameter in place of every parameter, a metric pulled back in the wrong direction, exchanged scalar data, and a source that stays fixed under a gauge change. The same run includes [the tests of the representation track](finite-type.md#reproduction).
