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

## Rocq

The Rocq development uses Corelib with universe polymorphism for objects and arrows. [ToposCategory](../hosts/rocq/ToposCategory.v) specifies a category with the same chosen universal constructions. [ToposArrows](../hosts/rocq/ToposArrows.v) and [ToposLogic](../hosts/rocq/ToposLogic.v) derive the rules for predicates. The theorem `holdSome` in [ToposExistence](../hosts/rocq/ToposExistence.v) proves both directions of the local witness characterization.

[ToposSyntax](../hosts/rocq/ToposSyntax.v) indexes terms by context and type. A formula is a term of type `TProp`. [ToposEvaluation](../hosts/rocq/ToposEvaluation.v) proves reindexing and substitution using pointwise equalities. [ToposSoundness](../hosts/rocq/ToposSoundness.v) proves three statements from a typed derivation with premises $H$ and goal $p$.

| Statement | Meaning for every interpretation of the atomic types |
|---|---|
| `sound` | At any stage, any valuation satisfying $H$ satisfies $p$. |
| `inclusion` | The support of $H$ factors through the support of $p$ over the context. |
| `interpret` | A model giving operations and proofs of the laws at the terminal stage satisfies $p$. |

[ToposReplay](../hosts/rocq/ToposReplay.v) compares the erasure of the typed derivation with the complete token stream. [ToposLocal](../hosts/rocq/ToposLocal.v) gives an independent statement of the diagonal example, including an explicit TPW/1 proof. The theorem `closed` applies any accepted proof from that premise when $A\to 1$ is epic. The common test supplies the generated TPW/2 proof to `closed`.

## Three-host replay

Use [755bdfd](https://github.com/hora-algebra/ToposProof/commit/755bdfd12305cddaf85628e85c68244a5fe0d5bf), CPython 3.13.5, Lean 4.37.0-rc1, Agda 2.9.0 and Rocq 9.2.0 with OCaml 5.5.2. Include `leanchecker` and `rocqchk` (or `rocq check`) on the path. The [command](../hosts/common.py) builds the metatheory and each host in fresh directories. Only the host built-ins are required.

```sh
python3 -I -S -B hosts/common.py
python3 -B -m unittest -q
```

| Corpus | Bytes | SHA-256 |
|---|---:|---|
| 22 TPW/1 derivations covering 23 opcodes | 482 | `325d753ea1c3ac79af1fc0599627540d53d11524dbaf31adeef9094fb5bc5b51` |
| TPW/2 `Local.diagonal` | 214 | `086f503e83c1c9e96da3727fed7abb645a2197a47f6a30eb4b60929a92e92e8b` |
| TPW/2 `Disk.KL_cancel` | 5,496 | `5b2191f2e957a04eb718a60c923ded81e23ab93cc0813bb3ce558e8394d38e2a` |

For the first row the digest includes each length as a four-byte big-endian prefix. The byte count excludes these prefixes. For each TPW/2 row the script also compares the binaries produced for the three hosts byte for byte. Each host checks the local example against a separately written sequent. For KL cancellation the [independent declaration](../examples/expected/Disk.tp) fixes the theory, the exact list of premises and the goal. The KL hypothesis still needs a proof in each intended model.

The three formalizations are independent. The theorem in one host does not establish correctness of a second host or of the common Python exporter. Lean proves a general encoder and decoder round trip. Agda and Rocq check the supplied typed tree and its erasure on each input. The comparison of theorem names with user intentions and the interpretation of theory identifiers remain outside those proofs. The example with no fixed point uses the integer-action model in Lean alone.


The clean run checked 42 project modules in Lean and ran `leanchecker` on the generated examples. The Lean audit permits `propext`, `Quot.sound` and `Classical.choice` in the host. Agda used safe mode without K. The independent Rocq checker reported no axioms, type-in-type dependencies, unchecked recursion or assumed positivity. Both Agda and Rocq rejected the four changes described above and three further changes to TPW/2 (a changed key, a redundant high part and an extra token). Both passed all 24 certificates and the three earlier fragment examples. The Python suite passed 186 tests.
