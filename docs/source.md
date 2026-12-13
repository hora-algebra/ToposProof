# Writing ToposProof proofs

[First proofs](#three-mathematical-examples) · [Kernel rules](core.md) · [Theory certificates](theory.md) · [Independent verification](wide.md) · [Reproduction](#reproduction)

A `.tp` file contains mathematical declarations and proof scripts. Checking a file and producing a closed certificate require Python 3.11+ and its standard library. The Lean translation is optional.

## A complete example

Save the following as `Identity.tp`.

```text
module Identity

sort V
op f : V → V

lemma congruence : ∀ x y, x = y ⇒ f(x) = f(y)
by
  intro x y h
  exact congr(t => f(t), h)
end

theorem twice : ∀ a b, a = b ⇒ f(f(a)) = f(f(b))
by
  intro a b same
  have inner := congruence[a,b](same)
  exact congruence[f(a),f(b)](inner)
end
```

```sh
python3 -I -S tp.py check Identity.tp --show
python3 -I -S tp.py build Identity.tp > identity.core
python3 -I -S toposproof.py check identity.core
```

The first command checks every proof in the source and prints the last theorem with its axiom dependencies and expanded statement. To select the lemma instead, add `--target congruence`. The second command lowers all referenced lemmas to applications of implication elimination, closes the operations universally and exposes each axiom as a premise. The third uses the standalone kernel in a new process. It needs neither the source nor the elaborator.

## Syntax

* Start a file `A.tp` with `module A`. An `import B` reads the sibling `B.tp`. Refer to its declarations as `B.name` or add `open B`. Imports must be direct to use a name. An unqualified name with two visible meanings is an error. The compiler keeps module identity in the symbols of a [theory certificate](theory.md). Identifiers use ASCII letters, digits and underscores and cannot start with a digit. A line comment begins with `--`.
* Declare an object with `sort V`, an operation with `op f : V → V`, or a type abbreviation with `type End := V → V`. The built-in types are `One` and `Prop`. Products `A × B` bind more tightly than arrows. Both associate to the right.
* `def fixed (e : End) (x : V) : Prop := e(x) = x` introduces a transparent abbreviation. Parameters and results have explicit types. Supplying the declared arguments substitutes them under binders with index shifts. Definitions and type abbreviations add no axioms. Definitions are nonrecursive.
* Terms include `unit`, `true`, `false`, `(x,y)`, `fst(p)`, `snd(p)`, `f(x,y)` for curried application, and `fun x => f(x)`. From strongest to weakest the binary connectives are `=`, `∧`, `∨` and `⇒`. Equality at `Prop` expresses equivalence. Write `p ⇒ false` for negation.
* Write `∀ x y : V, ...` or `∃ (x : V) (p : V → Prop), ...`. Types of bound variables may be omitted when simple type unification determines them from applications, equalities, projections and the expected type. For instance `∀ x, f(x) = x` determines the type of `x`. The formula `∀ x, x = x` requires a type. The occurs check rejects `f(f)`. The parser also accepts `forall`, `exists`, `fun`, `->`, `=>`, `*`, `&`, `|`, `⊤`, `⊥` and `λ`.
* Every `axiom` has an explicit statement. A `lemma` or `theorem` has a statement followed by `by`, the proof commands and `end`. Proofs can cite earlier declarations. Names introduced by a proof may differ from the statement's binder names. The front end rejects shadowing of a live name. The kernel sees indices only.

## Proof commands

| Command | Action |
|---|---|
| `intro x h` | Introduce one name per quantifier or implication, in order. |
| `have h := p` | Give a name to a proof with an inferable conclusion. Use `have h : P := p` to check a specified intermediate goal. |
| `apply p` | Use a proof of `A ⇒ B` for goal `B` and continue with `A`. |
| `obtain x h from p` | Eliminate an existential locally. The original goal is weakened under the fresh variable. |
| `ext x` | Reduce equality of arrows to equality after application to a fresh variable. |
| `cases p with h { ... } or k { ... }` | Finish the goal in both branches of a disjunction. |
| `exact p` | Finish with a proof expression. |

A proof expression may be a name, a block `{ ... }`, universal instantiation `p[x,y]`, or implication elimination `p(q,r)`. Chaining works, as in `second(KL)[a,b,x,y](same)`. The term arguments to a lemma are explicit. No proof search or classical principle is implicit.

* `both(p,q)`, `first(p)`, `second(p)`, `left(p)`, `right(p)`, `absurd(p)`, `truth` and `witness(x,p)` use the corresponding logical rules.
* `iff(p,q)` proves equality of propositions by implications in both directions. `refl`, `beta`, `proj`, `eta` and `unique` check respectively reflexivity, function beta, projection of a pair, product eta and uniqueness into the terminal object.
* For `p : x = y` and `q : P(x)`, `rewrite(t => P(t), p, q)` gives `P(y)`. The derived expressions `symm(p)`, `trans(p,q,...)` and `congr(t => f(t),p)` expand to transport and reflexivity. A fresh variable for transport prevents capture.

## Three mathematical examples

1. [Disk](../examples/source/Disk.tp) imports [Ring](../examples/source/Ring.tp). If every infinitesimal annihilates a scalar, the scalar vanishes. The proof applies the uniqueness part of Kock–Lawvere to the slopes of two affine maps. The weaker statement `separate` uses just `Disk.KL`.
2. [Split](../examples/source/Split.tp) proves both inverse identities for the kernel and fixed part of an additive idempotent that preserves differences. Its theorem has the same decoded sequent as the [earlier portable proof](../developments/splitting.py).
3. [Curvature](../examples/source/Curvature.tp) spells out both routes of the infinitesimal square. Two proposed curvature functions measured by the same transport agree. The proof uses two applications of separation and multiplication associativity. It assumes neither multilinearity of the competitor nor a choice of coordinates beyond the index type. Construction of the curvature function belongs to the [longer development](geometry.md).

## Other outputs

```sh
python3 -I -S tp.py build examples/source/Disk.tp --emit theory > disk.spec
python3 -I -S tp.py build examples/source/Disk.tp --emit certificate > disk.cert
python3 -I -S theory.py check disk.spec disk.cert
python3 -I -S tp.py build examples/source/Disk.tp --emit wire > disk.tpw
python3 -I -S tp.py build examples/source/Disk.tp --emit lean --namespace DiskProof > DiskProof.lean
```

The last command generates Lean source with a witness, a byte equality and a semantic theorem for models of the premises. The [replay command](../frontend/replay.py) below builds the required imports and checks these declarations. TPW/1 has [one-octet limits](wire.md) on counts and indices. For unbounded indices and an independently specified theorem, use [TPW/2](wide.md). The standalone JSON kernel has no such format bound. Both implementations are subject to host resource limits.

The elaborator is untrusted. Checking a generated proof certifies its elaborated conclusion under its actual assumptions. It cannot certify that a reader intended that conclusion. Inspect `--show` and the named axiom dependencies. An independent statement is needed to detect simultaneous replacement of a valid goal and its proof.

## Reproduction

At [ea10949](https://github.com/hora-algebra/ToposProof/commit/ea10949074edd31941fc57b1c9663a1e5dc941ad), with CPython 3.13.5 and Lean 4.37.0-rc1, run

```sh
python3 -B -m unittest -v test_frontend
python3 -I -S -B frontend/replay.py
```

The [tests](../test_frontend.py) compare all three goals, the types of the operations and the used axioms with the earlier books after removing injective module qualifiers. They reject a captured variable, a local witness escaping its scope, ambiguous or mistaken imports, an unannounced use of excluded middle, an omitted KL axiom, and independent changes to a goal and a proof. They exercise the standalone checker from a different working directory.


In the clean source run the audit covered 35 metatheory modules, 1,737 declarations and 525 public theorems. The added axiom and unsafe declaration probes were rejected. All three examples passed a fresh process running the pure checker, the Lean translation and `leanchecker`. Lean reported `propext`, `Classical.choice` and `Quot.sound` for the host-level semantic theorems.

| Source theorem | TPW/1 bytes | SHA-256 |
|---|---:|---|
| `Disk.KL_cancel` | 2,106 | `558dab6b87073638e3d94b4fee522d62132182f90af02dee0b9aba538eb1da7c` |
| `Split.split` | 1,053 | `f0354e6d6c1b21a20079e94ae70d9a150be459f8984c114e096241046977a3f3` |
| `Curvature.tensor_forced` | 8,028 | `ddf43f0be03c1762c90d80a15f438863b5398fc9d7b7486e19ec24e6d0493ccd` |
