# ToposProof 0.1.0 · source and replay record

The release is the Git tree at [51119423e48210fb9f6d0c5c56277fb6ddd8419a](https://github.com/hora-algebra/ToposProof/tree/51119423e48210fb9f6d0c5c56277fb6ddd8419a).
The [transcript](../release/transcript.txt) and these instructions accompany that tree.
Later development on main can change the test suite.

## Reproduce offline after installing the tools

Use a Linux x86-64 shell with the four executables on PATH. The
[manifest](../release/toolchains.json) specifies CPython 3.13.5, Lean 4.37.0-rc1
including the compiler revision, Agda 2.9.0 and Rocq 9.2 compiled with
OCaml 5.5.2. For the recorded run, Lean came from the release distribution,
Agda from [Agda-v2.9.0-linux.tar.xz](https://github.com/agda/agda/releases/tag/v2.9.0)
(SHA-256 `a9f9b19dc911b363e97f7f7938ae642d02e814f71d2e1eec5428825f1aede786`),
and Rocq from Debian's coq 9.2.0+dfsg-4+b2. The
[package table](../release/rocq-debian.sha256.txt) records package name,
revision and archive SHA-256. The hosts use their built-ins. No mathlib,
Agda standard library, Rocq Stdlib or Python package download is needed.
Install the binaries with their built-in libraries accessible under a fresh HOME.
From a checkout containing the recording, run

```sh
set -eu
rev=51119423e48210fb9f6d0c5c56277fb6ddd8419a
work=$(mktemp -d)
mkdir "$work/home" "$work/checkout"
git archive "$rev" | tar -x -C "$work/checkout"
(
  cd "$work/checkout"
  env -i HOME="$work/home" PATH="$PATH" LANG=C.UTF-8 \
    python3 -I -S -B release/replay.py
) > "$work/run.txt"
cmp release/transcript.txt "$work/run.txt"
```

Two separate exports, empty homes and fresh build directories produced
identical transcripts, SHA-256
`b43038759f83d169afe8005e58712d631a96e71a89859ca415c6af9f174e52b6`.
The recorder replaces checkout and temporary build prefixes and unittest
elapsed time. Other compiler build flags or changes in diagnostic output
can affect the comparison. Inspect a diff if the final line says
`PASS ToposProof 0.1.0` but cmp reports a difference. This checks the
source against installed tools. It provides no hermetic rebuild of the tools,
security sandbox or guarantee for arbitrarily large inputs.

## Checked results and assumptions

* All 30 Python tests pass, including a capture regression, tampered
  certificates, missing KL, a forged lemma reference and malformed packets.
  The [object audit](../release/object-audit.txt) recomputes 66 closed proof
  hashes and exact transitive axiom references, plus two declaration hashes.
  Pure proofs report `none`. In the core, assumptions become premises and
  operations become parameters. Dependencies describe this derivation only.
* The two TPW/1 inputs match their hashes. Lean verifies the categorical
  [soundness theorem](semantics.md) and [readback](wire.md) from those
  bytes. The transcript lists the inspected declarations. Typed soundness
  uses `propext` and `Quot.sound`. The decoder and concrete model checks
  also use `Classical.choice`. These are host principles. The object
  calculus has no general choice or excluded middle rule.
* [Agda and Rocq](portable.md) check the same inputs for their predicative
  fragment, including rejection examples and a missing premise. Agda uses
  `--safe --without-K`. Seven Rocq assumption reports are closed under the
  global context. Each host must trust its own type checker and runtime.
  The negative checks include the failure of Boolean negation to be idempotent.
* The Python checker trusts CPython and the core implementation for
  standalone judgments. Host replay verifies the particular serialized
  judgment independently. Inspect the decoded goal and the interpretation
  of each symbol to connect a checked result to the intended theorem.
  No proof establishes correctness of the Python frontend or translator.
  The older GR project has its [own check](../verification.txt).
  See [rights and dependencies](../RIGHTS.md).

## Compatibility policy

| Format | Contract |
|---|---|
| [ToposProof/1](core.md) | Closed core syntax, typing, substitution and proof rules |
| [ToposProof/Theory-1](theory.md) | Named declarations, exact assumptions, ordered lemma dependencies and translation |
| [TPW/1](wire.md) | Positional binary syntax, including the complete sequent and proof |

A release number identifies one tool snapshot. The format identifiers
version each contract separately. Readers reject unknown versions, fields
and opcodes. A change in meaning, scoping, required fields, opcode or arity
requires a new format version. A future generator can emit a different
proof of the same proposition. Byte identity across releases is required
only for pinned fixtures. Smaller backends must state their supported
fragment and reject unsupported inputs. Use the original checker for
historical reproduction and a current checker for fresh validation.
