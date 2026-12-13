# Checking the statements that Lean actually compiled

[Milestone P10](../NEXT.md#p10) · [Three-host proof replay](common-semantics.md#three-host-replay)

A theorem can retain its name while acquiring a premise. A script that only checks the exit code, the name and the number of declarations would then miss the change.

[Inventory.lean](../release/Inventory.lean) reads the types of the declarations in imported modules. It represents a type as a graph with explicit binding indices, binder modes, universe arguments, constant names, applications, projections and literals. Local binder names and source metadata are omitted. [The checker](../release/inventory.py) computes a SHA-256 digest of this representation and compares the kind, type digest and exact set of transitive host axioms against separately stored tables. These tables are a regression baseline obtained from compiled declarations. They do not certify that the original statements capture the intended mathematics.

| Source | Public entries |
|---|---:|
| [Metatheory](../release/first/metatheory.tsv) | 1,616 |
| [Gravity](../release/first/gravity.tsv) | 585 |
| [Smooth comparison](../release/first/comparison.tsv) | 2,646 |
| [Representation theory](../release/first/representation.tsv) | 516 |
| [Imported GR modules](../release/first/GR.tsv) | 3,275 |

Each row is keyed by module and declaration, including the module of origin for repeated generated lemmas. The tables distinguish `ToposProof.Deriv.sound`, which uses `propext` and `Quot.sound`, from `ToposProof.Wire.interpret`, which also uses `Classical.choice`. These are principles of the host logic. Axioms in an object-language theory, such as Kock–Lawvere, remain explicit hypotheses of a model.

## Reproduction

Use [b66e605](https://github.com/hora-algebra/ToposProof/commit/b66e6051f0e1ef98fb49c3db2d3e64a82e3305ee), CPython 3.13.5, Lean 4.37.0-rc1 and the dependencies pinned in `lake-manifest.json`. The output directory must be new.

```sh
lake exe cache get
python3 -I -S -B release/inventory.py audit --jobs 2
python3 -B -m unittest -q test_inventory
```

The fresh build checked 389 modules. All 8,638 public entries matched. The audit saw 11,482 distinct declarations including 3,528 public theorems and 12 compiler tag readers. The output file `audit/declarations.tsv` has 11,495 rows of data including private declarations and repeated compiler-generated lemmas. Its SHA-256 was `403b4fbeb0b3cdceb78c8db340a0fd12ef677831a29db39c296152e6735de2a2`. All three focused Python tests passed.

The four altered fixtures each compiled with the same declaration count. The checker rejected replacing the requested name with an unrelated one, weakening the conclusion to truth, adding a false premise, and retaining the statement while introducing propositional extensionality in its proof. Renaming bound variables passed.

## Boundary

The inventory tests types and axiom dependencies. It does not compare the bodies of arbitrary definitions. The [source audit](../TrackAudit.lean) separately checks local axioms, unsafe declarations and the implementation links of compiler-generated tag readers. The tables cover the static Lean modules imported by the four tracks. Combining the generated applications, smooth comparison, representation bridge and all three host runs in one clean replay is the remaining integration task.
