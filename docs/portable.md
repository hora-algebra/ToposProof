# Replay in Lean, Agda and Rocq

For current support for arbitrary elementary toposes, see the [common semantics](common-semantics.md). This page records the first programme.

P5 · 12/12 at [07b74bd](https://github.com/hora-algebra/ToposProof/tree/07b74bd5ca889e846d939b6fc2d24767df8a2acd).
The two [TPW/1](wire.md) inputs are identical across the three hosts.
The semantics and the mechanism for checking derivations differ.

| Host | Mechanism | Interpretation |
|---|---|---|
| [Lean](../metatheory/Certificate.lean) | Decode octets, reconstruct a derivation against the supplied statement, reduce acceptance in the kernel | Arbitrary elementary topos, all 23 core rules |
| [Agda](../hosts/agda/Replay.agda) | Check a typed reconstruction and compare the entire erased tree with an independent parse | Data in Set, propositions as types, constructive witnesses |
| [Rocq](../hosts/rocq/Replay.v) | Check a typed reconstruction and compare the entire erased tree with an independent parse | Data in Type, formulas in Prop, existential elimination into Prop |

## Reproduce

Use CPython 3.13.5, Lean 4.37.0-rc1, Agda 2.9.0 and Rocq 9.2.0.
Run the following commands at the pinned revision.

```sh
python3 -B -m unittest -v
python3 -B metatheory/check.py
python3 -B hosts/check.py agda
python3 -B hosts/check.py rocq
```

The Python suite at this revision has 30 tests. Each host builds in a
fresh temporary directory. Agda uses only its builtins, with safe mode
and without K. Rocq uses Corelib. The [host script](../hosts/check.py)
regenerates both witness files and checks exact agreement with the
published sources before invoking each compiler.

| Input | SHA-256 |
|---|---|
| [image.tpw](../certificates/image.tpw) | `5bc01a746579a67ac5d92a41a9bc7e3709d6fdb7c8d5ed1aef6d3ffa4801d978` |
| [kl.tpw](../certificates/kl.tpw) | `406a2e5804523057e56ac36e8590228b618ae2f4a58ace56c3757a19e6a41ab1` |

For other inputs use `python3 -I -S -B portable.py agda FILE.tpw ModuleName`
or substitute `rocq`. The output is source, which must still pass host
checking alongside the corresponding support modules.

## What is checked

The untrusted [renderer](../portable.py) proposes a statement, a typed
derivation, and a literal list of octets. The Agda and Rocq decoders
consume the full input, parse every node by arity and reject an invalid
version, unknown opcode, non-octet, truncation or trailing data.
Their acceptance type requires a derivation indexed by exactly the
context, premises and conclusion, and a proof by reduction that decoding
the bytes gives the entire erasure of that derivation. Erasure includes
hypothesis positions, terms, proof annotations and subderivations.
Parsing alone grants no acceptance. The renderer cannot justify a
different derivation simply by printing a successful flag.

Both [Agda](../hosts/agda/Semantics.agda) and
[Rocq](../hosts/rocq/Semantics.v) prove a substitution lemma for formulas
and semantic soundness by induction on the typed derivation. Their
[example](../hosts/agda/Examples.agda) [files](../hosts/rocq/Examples.v)
expose two consequences.

* For $e:X\to X$ with $e^2=e$, the image of $e$ is its fixed-point predicate.
* Given the five premises of [the cancellation proof](p3.md), if every
  $i(d)$ annihilates $b$, then $b=0$.

Each host checks failures too. An interpretation sending $e$ to Boolean
negation cannot supply the required law. Agda and Rocq use that example
to prove impossibility of the same derivation after dropping the law.
Both reject malformed input and distinguish a well-formed wrong rule
from the expected derivation. See also the [Lean rejection corpus](../metatheory/Corpus.lean).

## Limits

Agda and Rocq implement a predicative fragment. They support atomic
sorts, terminal and product types, function spaces and application.
Quantifiers may range over data, including functions. Equality at a
data type is host equality. Equality of formulas is interpreted as
logical equivalence, with the two-direction introduction rule. The
fragment excludes truth values as first-class data, lambda terms,
beta and function extensionality, and equality rewriting at Prop.
The renderer rejects operations outside this profile. These checks
do not certify an implementation of the full internal language in
those two hosts.

The three interpretations need not provide the same models. The Agda
and Rocq cancellation theorems are conditional on their respective
model assumptions. They construct no nondegenerate smooth model.
[Lean's categorical version](../metatheory/Readback.lean) explicitly
quantifies over changes of stage. Agda reports no unsolved metas or
unsafe features. Rocq reports the soundness and example theorems closed
under the global context. The Lean audit is recorded [separately](wire.md).
