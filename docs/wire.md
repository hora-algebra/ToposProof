# TPW/1 · exchange format and Lean replay

TPW/1 is a binary serialization of a **sequent and its derivation**. A
[theory book](theory.md) can be packed after verification. A
[pure certificate](core.md) has an empty operation context and premise list.
[wire.py](../wire.py) handles both. The portable unit is the octet sequence.
All units below are unsigned octets. No padding, strings, length header for
the whole packet or trailing bytes are permitted.

## Grammar

A packet begins with decimal octets 84, 80, 1, then

1. an operation count and that many types, index zero first,
2. a premise count and that many formulas in this context, index zero first,
3. a formula in the same context, the intended conclusion,
4. a proof of that conclusion.

Counts, indices and atom numbers occupy one octet each. Term and proof
sizes have no octet-sized length limit. ToposProof/1 itself has no 255-slot
limit. The TPW/1 exporter rejects counts and indices outside 0 through 255.
[TPW/2](wide.md) removes those width limits and supports a separate, named expectation.

Each node begins with its opcode, followed by its arguments in order, recursively.
An index is a single octet. In the type column, a and b denote types. In the
term column t and u denote terms. In the proof column p, q, r denote
proofs. All other proof arguments except i are terms.

| Opcode | Type | Term | Proof |
|---:|---|---|---|
| 0 | atom i | var i | hyp i |
| 1 | One | unit | truth |
| 2 | Prop | top | absurd p |
| 3 | prod a b | bot | intro p |
| 4 | arr a b | fst t | mp t p q |
| 5 | | snd t | both p q |
| 6 | | pair t u | first t p |
| 7 | | app t u | second t p |
| 8 | | eq t u | left p |
| 9 | | conj t u | right p |
| 10 | | disj t u | cases t p q r |
| 11 | | imp t u | gen p |
| 12 | | lam a t | inst t u p |
| 13 | | all a t | witness t p |
| 14 | | ex a t | unpack t p q |
| 15 | | | refl |
| 16 | | | rewrite t u v p q |
| 17 | | | beta |
| 18 | | | proj |
| 19 | | | eta |
| 20 | | | unique |
| 21 | | | ext p |
| 22 | | | iff p q |

Blank entries are invalid. Argument binding and typing are exactly the
[core rules](core.md#checking-a-derivation). For example the third term in
rewrite is a predicate body with one new variable. For theories the names
of atoms and operations are numbered in lexicographic order. Premises are
the used axioms in reverse lexicographic order, matching the hypothesis
stack. Shared lemma cuts stay in the proof. The pack command prints the
position-to-name map for readers. That map is outside the binary. Compare
the expected types, premises and conclusion at their positions. A name
or hash alone cannot validate their mathematical meaning.

## Compile an example

Run with Python 3.11 or later from the repository root.

```sh
set -eu
out=$(mktemp -d)
d=examples/theories
python3 -I -S -B theory.py compile "$d/idempotent.json" "$d/image.json" > "$out/image.cert"
python3 -I -S -B wire.py pack "$out/image.cert" "$out/image.tpw" --theory "$d/idempotent.json"
cmp "$out/image.tpw" certificates/image.tpw
python3 -I -S -B wire.py check "$out/image.tpw"
python3 -I -S -B wire.py lean "$out/image.tpw" --namespace ReplayImage > "$out/ReplayImage.lean"
cmp "$out/ReplayImage.lean" metatheory/ReplayImage.lean
python3 -B metatheory/check.py
```

Every generated Lean file states the intended sequent, embeds the exact
list of octets, and asks the kernel to reduce the verifier on these inputs.
A user can instantiate the resulting theorem with an elementary topos and
a [theory model](semantics.md). In particular, the operation values alone do
not discharge the premises. The generator supplies no Lean axiom or proof
of the conclusion. It is still the reader's responsibility to inspect
the statement and its relationship to the intended application.

## Replay record for P4 and the Lean part of P5

Tested [50c04e2](https://github.com/hora-algebra/ToposProof/tree/50c04e27b3c5dcdb90ccfeec6c0512eb93efdf73)
with CPython 3.13.5 and Lean 4.37.0-rc1. Run `python3 -B -m unittest -v`
(27 methods at this revision) and `python3 -B metatheory/check.py`.
The latter compiles the proofs from source in an empty build directory.

**P4 · final 4/4.** [WireTerms](../metatheory/WireTerms.lean) reconstructs
intrinsically typed syntax. [WireProof](../metatheory/WireProof.lean)
returns a derivation indexed by the premises and exact conclusion.
[Certificate](../metatheory/Certificate.lean) checks the caller's entire
statement, uses the input length as a recursion bound and requires end of
input. `Wire.sound` takes acceptance of these bytes to a subobject inclusion
in an arbitrary elementary topos. `Wire.interpret` takes acceptance and a
model of the assumptions to the semantic conclusion. Neither theorem
assumes correctness of Python or extends the category with an NNO.

**P5 · Lean 4/4.** [Tests](../test_wire.py) regenerate the two binaries,
check the literal input lists and compare the outputs byte for byte.
[Corpus](../metatheory/Corpus.lean) exercises every pure proof opcode,
rejects malformed data, tampering, an extra suffix, a mismatched expected
goal, scope violations and an erased axiom. In addition
[ModelFailure](../metatheory/ModelFailure.lean) proves that no lawful
interpretation of the idempotent theory can have Boolean negation as
its operation. Theorems below are obtained by kernel reduction and the
general soundness result. No native decision procedure is trusted.

| Input | Semantic result in [Readback](../metatheory/Readback.lean) |
|---|---|
| [image.tpw](../certificates/image.tpw), 113 octets | Given an arrow with $e^2=e$, the existence of a preimage on an epi cover is equivalent to $ey=y$ at any stage. The construction derives the required model from that single arrow equation. |
| [kl.tpw](../certificates/kl.tpw), 2232 octets | Given the five [used axioms](p3.md), cancellation holds in every parameter context. Test $i(d)b=0$ over **every** change of stage before concluding $b=0$. |

The Lean reports for the decoded theorems include propext, Classical.choice
and Quot.sound. The [typed derivation theorem](semantics.md) alone omits
Classical.choice. Neither audit adds those principles to ToposProof.
The byte decoder is a separate checked implementation. No theorem asserts
equivalence of all Python and Lean executions, correctness of arbitrary
front ends, or protection against resource exhaustion.

## Discharge of unique description

An optional flag, `python3 -I -S -B wire.py lean FILE.tpw --discharge-descriptions`,
adds a second interpretation theorem `reduced`. The
[object-level schema](../developments/description.py) explicitly assumes

$$
\forall R:A\to B\to\Omega.\quad
((\forall x.\exists y.\,Rxy)\land
 (\forall x,y,z.\,Rxy\Rightarrow Rxz\Rightarrow y=z))
\Rightarrow \exists f:A\to B.\forall x.\,Rx(fx).
$$

[Lean](../metatheory/Description.lean) proves this formula at every parameter
stage in any elementary topos. The relation projects epimorphically by
totality and monomorphically by uniqueness at every stage. Its classifier
then yields a section. Currying the second projection of that section
gives the desired function. No well-pointedness or choice principle for
arbitrary relations is required. `description_valid` reports `propext`
and `Quot.sound`. The decoder and the decidable-equality filter also
report `Classical.choice` in Lean.

The compiler may suggest instances. Lean compares each premise with the
typed syntax of the established formula. The [regression](../metatheory/DescriptionExample.lean)
supplies an extra hint for a premise whose uniqueness condition was
replaced by truth. This premise survives filtering. The original ToposProof
certificate and its dependency audit still include the description premise.

## Typed witnesses for large packets

The first attempt to replay the 31,151-octet [complement proof](linear.md)
by reducing the complete parser in one equality exceeded recursion and
memory limits. The alternative renderer factors the typed proof into a
sequence of shared terms and derivations.

```sh
d=$(mktemp -d)
python3 -I -S -B typed.py certificates/split.tpw --namespace Splitting > "$d/Splitting.lean"
python3 -I -S -B metatheory/replay.py
```

The first command prints Lean source into a file for inspection. The
second independently builds the support modules and checks generated
examples from scratch. The [renderer](../typed.py) has no privilege.
The Lean kernel checks each rule in [Deriv](../metatheory/Deduction.lean).
A [Witness](../metatheory/Erasure.lean) must inhabit the supplied sequent
and prove that erasing the typed tree, including annotations, gives the
**entire supplied list of octets**, starting at the header. The example
suite includes all 23 rules and a proof that changing the last hypothesis
position in the image example changes its erasure.

Both paths use the same semantic soundness theorem. They give independent
checks for concrete packets. There is no proved round-trip theorem for
all possible inputs. The erasure writer works on natural numbers and
has no separate range check. For exchange, supply a genuine octet string.
Changing both the input and the claimed theorem is outside the trust
boundary. Pin the original input and inspect the interpretation.
