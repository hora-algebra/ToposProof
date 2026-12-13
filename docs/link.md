# Linking proofs

[Theory files](theory.md) · [TPW/1](wire.md) · [Semantic soundness](semantics.md)

When a proof uses ten lemmas, each lemma can be checked once in the context of its direct inputs. [link.py](../link.py) selects the transitive closure of one or more theorems in a theory book. It encodes each row as an ordinary TPW/1 sequent. The checker validates all source rows, including unused ones. A missing reference, forward reference or cyclic dependency is an error.

For a small example, inspect the dependency report or write a Lean file.

```sh
python3 -I -S link.py examples/theories/idempotent.json examples/theories/image.json image_fixed
python3 -I -S link.py examples/theories/idempotent.json examples/theories/image.json image_fixed --lean > Linked.lean
```

The report includes the sorted sort and operation names, retained axioms, targets, direct inputs and packet hashes. The digest covers the canonical JSON of this report before adding the digest field. Each packet records the typed signature, premise list and conclusion. Multiple targets share the **union** of their external assumptions. Use one target for a minimal dependency report for that derivation.

## Syntactic cut

[Link.lean](../metatheory/Link.lean) proves weakening by appending hypotheses to a proof context. This leaves existing indices unchanged. Under a term binder, weakening commutes with the shift of hypotheses. For a packet with premises $B_1,\dots,B_n$ and goal $C$, discharge each premise by implication introduction, append the ambient list $H$ of permitted axioms, and use modus ponens with a proof of each $B_i$ from $H$. The result has type `Deriv H C`. This uses the original internal rules.

The Lean output gives each step an explicit typed witness whose erasure must be the supplied bytes. A step can use a declared axiom by index or the actual derivation produced at an earlier step. In particular, matching a predecessor name has no force in Lean without a term of the correct type. The output exports `proof_NAME`, a general subobject inclusion `valid_NAME`, and `interpreted_NAME` for every model of the external assumptions. The Python generator, source-level names and digest are outside the trust boundary of this deduction. As with the single-packet path, a reader must match the displayed assumptions and goal to the intended theorem.

## Evidence

At [f9c4d77](https://github.com/hora-algebra/ToposProof/tree/f9c4d77d50de28ba43315b25192d621ccd7ad1db) run with CPython 3.13.5 and Lean 4.37.0-rc1 from the root

```sh
python3 -B -m unittest -q
python3 -I -S -B metatheory/check_links.py
```

The clean [replay](../metatheory/check_links.py) built 28 Lean modules and audited 1,580 declarations, including 458 public theorems. The host allows `propext`, `Classical.choice` and `Quot.sound`. The 60 Python tests include comparisons of decoded target formulas with the single-packet version. The product rule and KL cancellation use eleven packets with digest `eb8e7aa2fb7cf7113463bdb7fbf12cb23215e553054c9110f5bf70f6da13f53c` and the union of their [scalar hypotheses](smooth-model.md#reproduction). Both semantic theorems were accepted. On a separate three-step example, Lean rejected a wrong predecessor and a changed byte after generation. The new path currently targets Lean. Existing Agda and Rocq examples retain their published scope.

## Shared constructor graphs

For larger books, `--packed` on `link.py` selects a second Lean spelling of the **same TPW/1 packets**. Run from the repository root in a temporary build directory with the usual Lean modules available.

```sh
build=$(mktemp -d)
export LEAN_PATH="$build"
python3 -B -c 'import sys, pathlib, metatheory.check as m, backend.graph as g
p = pathlib.Path(sys.argv[1])
m.build(p)
g.build(p)' "$build"
python3 -I -S -B link.py examples/theories/idempotent.json examples/theories/image.json \
  image_fixed --packed > "$build/ImageGraph.lean"
(cd "$build" && lean -DwarningAsError=true -o ImageGraph.olean ImageGraph.lean && leanchecker -v ImageGraph)
```

The [Python generator](../backend/graph.py) supplies the implicit arguments of `Tm` and `Deriv` explicitly and numbers repeated subterms once per packet. The [elaborator](../backend/Graph.lean) turns backward references and an allowlist of constructors into applications. It also accepts a separate list of decimal bytes. The surrounding Lean definitions still specify the context, premises and goal in ordinary syntax. The kernel must accept the proof at that sequent and reflexivity at the equation between the full erasure and the supplied bytes. This introduces no evaluation oracle, proof rule or new wire opcode. The general `link.py --lean` route works without the graph elaborator.

At [83adf6d](https://github.com/hora-algebra/ToposProof/tree/83adf6d1bdc9fcc79d6b5b49ce7374173dddf11c), run

```sh
python3 -B -m unittest -q
python3 -I -S -B backend/check.py
```

The 70 Python tests include agreement of each packet with the decimal list. The [Lean checks](../backend/check.py) cover 18 examples containing all 23 proof rules and the same eleven-packet calculus example above. `leanchecker` replays the emitted declarations in the kernel after elaboration. It uses Lean's kernel again and trusts the imported environment. Six post-generation changes must fail. They change the magic octet, replace a proof of truth from truth by another well-typed proof, introduce an out-of-range byte, use an unknown constructor, refer to a nonexistent earlier node or supply a rule of the wrong type. The two truth derivations have the same conclusion and different TPW/1 encodings.

## Checking large proofs in several modules

A long Lean elaboration may hold on to several large derivations at once. The `modules` function in [link.py](../link.py) uses the same declaration writer across files. It closes a file before the next whole packet would take it past a byte budget, measured on the uncompressed TPW/1 input. A single packet larger than that budget occupies its own file. Each file imports the preceding file and continues in the same namespace. The last file also exports the inclusion and model theorems. Lean checks every link across a boundary using the type of the earlier derivation. This budget does not bound resident memory.

[Geometry replay](../gravity/geometry.py) defaults to `--module-bytes 48000`. Use `--module-bytes 0` for a single file. Both modes accept `--packed`. Splitting never changes the plan digest. The [unit test](../test_link.py) compares the emitted declarations in both encodings with several boundary choices including one packet per file.

At [ac0b7cc](https://github.com/hora-algebra/ToposProof/tree/ac0b7ccd5957444b3452c8eabb805f3fedcee411), run

```sh
python3 -B -m unittest -q test_link
python3 -I -S -B backend/check.py
```

All six Python tests passed. The clean Lean run with the [pinned toolchain](smooth-model.md#reproduction) audited 28 modules and 1,580 declarations. The two audit fixtures failed as required. `Series` links the proofs of truth and reflexivity into a proof of the conjunction in a third module. `leanchecker` replayed each of the three modules. Replacing the reference to the first proof with the second (`CrossLink`) and changing one byte in the middle file (`CrossByte`) both failed in Lean. The 18 rule cases, eleven calculus packets and six earlier corruption tests passed as before. The host reports used only `propext`, `Classical.choice` and `Quot.sound`.

## Sharing witnesses across books

A single run of [the geometry checker](../gravity/geometry.py) with `--packed --share` keeps a dictionary from the full TPW/1 bytes to a previously checked module and packet number. The first matching book wins. Each source book is still checked independently, including every row outside the requested dependency closure. The output includes the number of reused packets and their original byte counts. This option affects Lean generation only. No persistent cache or additional trusted certificate format is involved.

For example, a second book can import a witness named `Past.packet8` for a step named `packet3`. It writes its own statement and byte literal, then checks `Past.packet8` at type `Witness stmt3 bytes3`. It separately builds `packet3.link` with the local premises and earlier results in the second book. Neither the other book's theorem name nor its full axiom context is evidence for the step.

At [38d83f9](https://github.com/hora-algebra/ToposProof/tree/38d83f9f4c2c0bdf770480396e3573f69411093e), run

```sh
/usr/bin/python3 -B -m unittest -q test_link test_graph
/usr/bin/python3 -I -S -B backend/check.py
```

Eleven Python tests passed. The fresh Lean build audited 28 modules, 1,580 declarations and 458 public theorems. `leanchecker` replayed the three imported witnesses and a fresh use of conjunction elimination. Changing a byte in the second book, substituting a different packet or changing a local input all failed after generation (`SharedByte`, `SharedPacket` and `SharedEdge`). The first run of the negative test matched the wrong capitalization in Lean's type error. The revised test checks the diagnostic from imported witnesses. The previous positive and negative tests also passed. The host axiom reports remained within `propext`, `Classical.choice` and `Quot.sound`.
