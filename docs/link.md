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
