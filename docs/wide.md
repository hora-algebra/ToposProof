# TPW/2 · exchanging a proof of a specified theorem

[Source language](source.md) · [Shared opcodes](wire.md#grammar) · [Lean proof](../metatheory/Wide.lean) · [Replay](#reproduction)

Suppose a reader wants a proof of infinitesimal cancellation. A sender can supply a perfectly valid proof of a weaker proposition. To detect that exchange, the reader keeps a separate copy of the expected signature, assumptions and conclusion. The verifier checks all of them.

## Try it

From the repository root with Python 3.11 or later, build the [proof](../examples/source/Disk.tp), then check against the [reader's declaration](../examples/expected/Disk.tp).

```sh
set -eu
out=$(mktemp -d)
python3 -I -S -B tp.py build examples/source/Disk.tp --emit wire2 > "$out/disk.tpw2"
python3 -I -S -B tp.py verify "$out/disk.tpw2" --expect examples/expected/Disk.tp
python3 -I -S -B tp.py verify "$out/disk.tpw2" --expect examples/expected/Disk.tp \
  --lean --namespace PinnedDisk > "$out/PinnedDisk.lean"
```

The two module graphs can live on different machines. The expectation graph contains no proofs. Its entry ends with a single declaration.

```text
expect KL_cancel using [KL, Ring.add_zero, Ring.add_assoc, Ring.add_neg, Ring.dist] :
  ∀ r : R, (∀ t : D, mul(inc(t), r) = zero) ⇒ r = zero
```

Bound names may differ. Operation and axiom names are qualified by their defining modules. Alias and definition bodies are expanded where used. The reader can reorder the `using` list. The kernel orders the hypothesis stack by the reverse lexicographic order of internal keys. Duplicate or unknown axioms fail. An extra premise fails even when its formula is provable. The list fixes the exact open sequent. It gives no guarantee of minimal dependence.

## Byte format

1. The magic bytes are `54 50 02` in hex.
2. A natural number gives the length of the identity in tokens. The identity follows. The named profile uses the ASCII octets of [deterministic JSON](../wire2.py) with keys `signature`, `axioms`, `premises` and `target`. This covers every declared sort and operation, all available axiom formulas including unused ones, the chosen names in stack order and the qualified target. The verifier compares the whole value.
3. The remaining tokens follow the [TPW/1 body grammar](wire.md#grammar) starting with the context length. They encode the types, hypotheses, goal and derivation. The expected goal is checked structurally here. No trailing data is allowed.

Every natural number, including opcodes and lengths, uses unsigned LEB128. Each byte supplies seven low-order payload bits. Its high bit signals another group of seven bits, with the least significant group first. A multi-byte value must end with a nonzero payload. Thus 127, 128, 255 and 256 have hex encodings `7f`, `80 01`, `ff 01` and `80 02`. Zero is `00`. Appending a zero group to represent the same value fails.

| Bound | TPW/1 | TPW/2 |
|---|---|---|
| Atom, variable and hypothesis indices | 0 to 255 | Any natural number |
| Operation and premise counts | 0 to 255 | Any natural number |
| Variable or hypothesis in an initial stack of length `m` | Index strictly below `m` | Same scope check |
| Identity | Supplied outside the binary | Counted list, empty for anonymous examples |
| Lean decoder fuel | Number of octets | Length of the reconstructed token packet |

An index of 255 needs at least 256 entries in scope. TPW/1 can reach that index underneath binders even though its initial counts stop at 255. Neither format gives a token budget for the entire proof. Both require a finite tree. The implementation is subject to host memory, recursion depth and checking resources. In particular, the unbounded Lean theorem does not predict whether a concrete Python or Lean run will fit in memory.

## What Lean proves

* [Terms](../metatheory/RoundTerms.lean), [proofs](../metatheory/RoundProof.lean) and [complete statements](../metatheory/RoundHeader.lean) round-trip with a suffix invariant. For TPW/1 every emitted token must be below 256. The proof covers all 23 rule opcodes and both projections.
* [Varint](../metatheory/Varint.lean) proves both directions of the integer codec. All emitted bytes lie in 0 through 255. Any accepted stream is the canonical encoding of the decoded numbers.
* [Wide](../metatheory/Wide.lean) proves `decode key q (encode key q d) = some d` for **every** typed derivation `d` of `q`. Conversely, successful decoding to `d` implies byte-for-byte equality with its encoding. The final token comparison is part of the decoder. `truncated` excludes every proper prefix even for a different expected key and goal. `reject` excludes nonempty suffixes and changes to either the identity or the sequent.
* [Boundary](../metatheory/WideExamples.lean) builds contexts and premises of length `n+1` and a proof using the variable and hypothesis at position `n`. It proves those positions and instantiates the general theorem at 254, 255, 256 and 65536. It also covers arbitrary atom indices and concrete rejected encodings.
* `Wide.sound` gives inclusion of subobjects in every elementary topos. `Wide.interpret` supplies the conclusion when a model of exactly those premises is given. The generated Lean file constructs the typed derivation, checks the incoming bytes by kernel reduction and uses the equivalence `Wide.validEncoding` to prove acceptance.

The [local example](../examples/source/Local.tp) uses a local inhabitant of $A$ to derive $\exists x,y:A,\ x=y$. In the [integer action model](../examples/replay/Local.lean), translation on the integers has no fixed point. The interpreted conclusion holds and a global witness is impossible. This application also proves that a simultaneous switch to the original premise and its one-step proof is accepted on its own and rejected against the requested diagonal.

## Trust boundary

The [reader](../frontend/expectation.py) elaborates a separately supplied declaration. The checker requires every referenced atom, including in proof annotations, to occur in its signature. Lean takes the identity as an opaque sequence of natural numbers and the sequent as typed data. Its theorems do not verify the Python parser, the translation of names or the reader's choice of axioms. The separate hand-written Lean statement for the diagonal checks the interpretation of this example. A reader replacing the expectation along with the proof changes what is being requested. The format makes no claim about authorship or authentication.

## Reproduction

Pinned source [7194a22](https://github.com/hora-algebra/ToposProof/commit/7194a227f110603f7014e3d350d65817f74024d7) uses the [pinned Lean toolchain](../lean-toolchain), including `leanchecker`. No mathlib checkout is needed for this track.

```sh
python3 -I -S -B frontend/interchange.py
python3 -B -m unittest -q test_wire2 test_wire test_frontend
```

The [replay](../frontend/interchange.py) checks the metatheory, regenerates both named packets, verifies the separately authored expectations and rechecks the compiled modules. The [tests](../test_wire2.py) change scope, counts, names, an unused axiom, formulas, byte framing and entire proofs.

| Theorem | Octets | SHA-256 |
|---|---:|---|
| `Local.diagonal` | 214 | `086f503e83c1c9e96da3727fed7abb645a2197a47f6a30eb4b60929a92e92e8b` |
| `Disk.KL_cancel` | 5496 | `5b2191f2e957a04eb718a60c923ded81e23ab93cc0813bb3ce558e8394d38e2a` |

At that revision, a clean archive replay with CPython 3.13.5 checked **42 Lean modules, 2,406 declarations and 843 public theorems** in the metatheory dependency graph. The axiom allowlist was `propext`, `Classical.choice` and `Quot.sound`. Adding an axiom or an unsafe definition failed the audit. Both packet modules and the integer action application passed `leanchecker`. Changing the expected key or changing the bytes after Lean generation failed kernel reduction. The full `python3 -B -m unittest -q` run passed all 180 tests.
