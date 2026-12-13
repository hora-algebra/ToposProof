# Common semantics for elementary toposes

[Source language](source.md) · [TPW/2](wide.md) · [Lean semantics](semantics.md) · [Earlier portable fragment](portable.md)

The same existential proof can have different meanings in different hosts. In the earlier Agda profile, an existential contained a witness in the current environment. In a topos, a witness can require a change of stage. The test below uses that difference.

## The local test

[Local.tp](../examples/source/Local.tp) assumes that $A$ is inhabited. It uses existential elimination on a local element $a$, then introduces the pair of witnesses $a,a$ for the diagonal.

$$
\exists a:A.\top \quad\vdash\quad \exists x:A.\exists y:A.\ x=y .
$$

The reader fixes the [axiom and conclusion](../examples/expected/Local.tp) separately. In a topos the premise holds if $A\to 1$ is an epimorphism. The regular action of the integers on themselves is an example. Its underlying set contains zero, and translation by one has no fixed point. The [Lean application](../examples/replay/Local.lean) verifies simultaneously that the conclusion holds and that there is no global element. The proof never asks for a section of the epimorphism.

## Agda

The new [Agda modules](../hosts/agda/Topos/Category.agda) use only builtins, with `--safe --without-K --no-libraries -W error`. Object and arrow universes can differ. Fix the following data.

* A category with chosen terminal object, binary products, exponentials and equalizers. The classifier includes its pullback property and uniqueness.
* One object for each atomic type. Each operation in the context is interpreted by an arrow from the stage. A [theory model](../hosts/agda/Topos/Soundness.agda) at the terminal stage supplies the operation values and validity of the hypotheses.

[Arrows](../hosts/agda/Topos/Arrows.agda) derives predicate extensionality from uniqueness of the classifier, and equality from the classifier of an equalizer. [Logic](../hosts/agda/Topos/Logic.agda) constructs the connectives. For example, implication is the equality of the meet with its left argument. It holds just when the second predicate follows from the first at every further stage.

[Existence](../hosts/agda/Topos/Existence.agda) defines $\exists a.\,p(a)$ as the least upper bound of the family by quantifying over the classifier. Its main theorem `hold-some` proves that this predicate holds at $X$ exactly when there are an epi $e:Y\to X$ and a map $a:Y\to A$ with $p(e,a)$ true. Going forward, take the support of $p$ in $X\times A$ and prove its projection to $X$ epic. Going back, introduce the witness after pulling along $e$ and descend the equality of the resulting predicate with truth.

[Syntax](../hosts/agda/Topos/Syntax.agda) allows the classifier as the input or output of a map. [Evaluation](../hosts/agda/Topos/Evaluation.agda) and [substitution](../hosts/agda/Topos/Substitution.agda) compare environments pointwise under every binder. [Soundness](../hosts/agda/Topos/Soundness.agda) proves the proposition for all typed derivations and all stages. It also gives inclusion of the classified subobjects. Existential elimination uses an epi cover, function extensionality uses exponential eta, and equivalence of propositions yields equality of their classifying arrows.

[Replay](../hosts/agda/Topos/Replay.agda) checks a typed tree against every token of the input. The comparison includes the context, premise order, goal, variable and hypothesis indices, annotations and all subproofs. TPW/1 uses a byte test. TPW/2 decodes the canonical variable-length integers and compares the identity as well. The parser for user-facing names and the exporter remain outside the Agda proof. The [local application](../hosts/agda/Topos/Local.agda) fixes the actual formula and proves the result for every object whose terminal map is epic. The concrete action model is supplied on the Lean side.

## Agda replay

Use [31f3dd0](https://github.com/hora-algebra/ToposProof/commit/31f3dd02ff8b355eecc0357d8874887ca9e3d9cd), CPython 3.13.5 and Agda 2.9.0. The [replay command](../hosts/check.py) uses a fresh directory.

```sh
python3 -I -S -B hosts/check.py agda
python3 -B -m unittest -q test_hosts_full test_portable test_wire2
```

To translate the proof yourself, run the following at the repository root.

```sh
set -eu
out=$(mktemp -d)
python3 -I -S -B tp.py build examples/source/Local.tp --emit wire2 > "$out/local.tpw2"
python3 -I -S -B hosts/emit.py agda "$out/local.tpw2" WideLocal \
  --expect examples/expected/Local.tp > "$out/WideLocal.agda"
agda --safe --without-K --no-libraries -W error -i hosts/agda -i "$out" "$out/WideLocal.agda"
```

The clean run passed the three earlier examples, [22 typed examples](../hosts/exercise.py) covering all 23 core opcodes, and both [pinned TPW/2 binaries](wide.md#reproduction) for `Local.diagonal` and `Disk.KL_cancel`. The generated local example was checked against the hand-written formula. Agda rejected four changes made after generation, including a different valid proof of the same goal, an extra premise, a false goal and an altered byte. The focused Python run passed 19 tests. A full run of `python3 -B -m unittest -q` passed 184 tests.
