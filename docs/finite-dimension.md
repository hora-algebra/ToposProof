# Finite dimension and indecomposability

[Formulas](../developments/finite.py) · [Primitive spaces](../developments/primitive.py) · [Isomorphisms](../developments/isomorphism.py) · [Tests](../test_finite.py)

Work in the [theory of vector spaces](linear.md) $V$ over a discrete field $R$.

## The formulas

For an external natural number $n$ let $V^0=1$ and $V^{n+1}=V^n\times V$. For
$a\in R^n$ and $v\in V^n$ write $a\cdot v$ for the linear combination, starting
from $0$ and adding one term at a time. **Free of rank** $n$ means

$$
\mathrm{Free}_n\equiv\exists v:V^n.\ \forall x:V.\ \exists a:R^n.\
x=a\cdot v\ \land\ \forall b:R^n.\ (x=b\cdot v\Rightarrow b=a).
$$

A space is **primitive** if every linear idempotent is zero or the identity,

$$
\mathrm{Prim}\equiv\forall f:V\to V.\ (f\text{ linear}\land f^2=f)\Rightarrow
(\forall x.\ fx=0)\lor(\forall x.\ fx=x),
$$

and **indecomposable** if it is also nonzero,

$$
\mathrm{Ind}\equiv\neg(\forall x.\ x=0)\ \land\ \mathrm{Prim}.
$$

For two spaces over the same scalars

$$
V\cong W\equiv\exists f:V\to W.\ \exists h:W\to V.\
f\text{ linear}\land hf=1\land fh=1.
$$

Let $U$ be a sort of codes with a relation $\mathrm{iso}$ on $U$ and a predicate
$\mathrm{prim}$. That **a list of** $n$ **codes meets every primitive class** means

$$
\mathrm{Type}_n\equiv\exists c:U^n.\ \forall x:U.\ \mathrm{prim}(x)\Rightarrow
\bigvee_{i\le n}\mathrm{iso}(x,c_i).
$$

The empty disjunction is $\bot$. In this last formula $\mathrm{iso}$ and
$\mathrm{prim}$ are arbitrary relations. An application must supply their meaning.

## The schemas

$\mathrm{Free}_n$ and $\mathrm{Type}_n$ are families of formulas indexed by
external numbers. The language has no sort of natural numbers here, so
"$V$ is finite dimensional" is not one formula. A bound $N$ gives the single formula
$\mathrm{Free}_0\lor\cdots\lor\mathrm{Free}_N$. All existentials and
disjunctions are internal. In sheaves the basis, the list of codes and
the choice of a disjunct may be available only after passing to a cover.

[FiniteCheck](../representation/FiniteCheck.lean) is
[generated](../representation/finite_signature.py) from the Python formulas. It
proves by reflexivity that they are the terms of
[FiniteSyntax](../representation/FiniteSyntax.lean), including the types and
order of the free operations. For the two schemas it covers $n=0,1,2,3$.

## Splittings

Recall that $\operatorname{Direct}(P,Q)$ says that $Q$ is a subspace and that every
vector is uniquely $u+w$ with $u\in P$ and $w\in Q$. The theorem
`primitive_iff_complements` is the equality in $\Omega$ of $\mathrm{Prim}$ and

$$
\forall P,Q:V\to\Omega.\ P\text{ a subspace}\Rightarrow\operatorname{Direct}(P,Q)\Rightarrow
(P=0\land Q=V)\lor(P=V\land Q=0).
$$

Here $P=0$ abbreviates $\forall x.\ P(x)\Rightarrow x=0$ and $P=V$ abbreviates
$\forall x.\ P(x)$.

* From a decomposition, unique description produces the projection to $P$. It
  is a linear idempotent. If it is zero then $P=0$ and $Q=V$. If it is the
  identity then $P=V$ and $Q=0$.
* From an idempotent $f$ use $P=\operatorname{im}f$ and $Q=\ker f$. The map is
  given, so this direction does not use description.

## Rank one

If $v$ is a basis with one element and $f$ is a linear idempotent, then
$f(v)=cv$ for a unique $c$, and uniqueness gives $c^2=c$. The field axiom decides
$c=0$ or $cr=1$ for some $r$. In the second case $c=c(cr)=cr=1$. Hence
$\mathrm{Free}_1\Rightarrow\mathrm{Ind}$.

The field itself is free of rank one with basis $1$. The
[interpretation](../developments/line.py) of $V$ as $R$ carries the formulas
above to the ones proved in `line_indecomposable` and `line_free`. Compare
[the sharp test](linear.md#a-sharp-test-in-rank-one). Asking for a complement of
every subspace of this line is equivalent to excluded middle. Primitivity
concerns only the complements that are given.

## Principles

The axioms are those reported for these derivations. Deleting any one of
them rejects the derivation. This does not show that every proof needs them.

| Statement | Axioms used |
|---|---|
| `primitive_to_complements` | `describe`, `scale_sum`, `v_assoc`, `v_comm`, `v_zero` |
| `complements_to_primitive` | `scale_sum`, `v_assoc`, `v_comm`, `v_neg`, `v_sub`, `v_zero` |
| `primitive_iff_complements` | the union of the two rows above |
| `free_one_indecomposable` | `field`, `nontrivial`, `mul_assoc`, `mul_comm`, `mul_one`, `add_zero`, `action`, `unit`, `scale_sum`, `sum_scale`, `v_assoc`, `v_comm`, `v_neg`, `v_sub`, `v_zero` |
| `line_nonzero` | `nontrivial` |
| `line_primitive` | `field`, `mul_assoc`, `mul_comm`, `mul_one`, `add_assoc`, `add_neg`, `add_zero`, `dist` |
| `line_indecomposable` | the union of the two rows above |
| `line_free` | `add_zero`, `mul_comm`, `mul_one` |
| `iso_refl`, `iso_symm` | none |
| `iso_primitive`, `iso_indecomposable` | `v_assoc`, `v_neg`, `v_zero`, `w_assoc`, `w_neg`, `w_zero` |

The last row states $V\cong W\Rightarrow(\mathrm{Prim}_V=\mathrm{Prim}_W)$ and the
same for $\mathrm{Ind}$. An isomorphism conjugates idempotents. The group laws are
used only for $f(0)=0$.

`describe` is [unique description](linear.md#retractions-and-complements) for
relations from $V$ to $V$. It holds in every elementary topos. No theory above
has excluded middle or a choice principle among its axioms.

## Reproduction

From the repository root

```sh
d=$(mktemp -d)
python3 -B -m unittest -v test_finite test_complement test_line test_linear
for part in "primitive space" "primitive line" isomorphism
do
  python3 -B -m developments.$(echo $part) theory > "$d/theory"
  python3 -B -m developments.$(echo $part) book > "$d/book"
  python3 -I -S -B theory.py compile "$d/theory" "$d/book" > "$d/cert"
  python3 -I -S -B theory.py check "$d/theory" "$d/cert"
done
python3 -B representation/finite_signature.py | cmp - representation/FiniteCheck.lean
```

The tests check the exact goals and axioms. They reject the derivations
after deleting idempotence, uniqueness of the decomposition, uniqueness of
coordinates or one of the two inverse laws. Compiling a book checks all its
theorems. The last command compares the Lean file with the generator. Lean
then checks that file after `FiniteSyntax`.
