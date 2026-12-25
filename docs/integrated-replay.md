# Integrated replay of the first programme

[Milestone P10](../NEXT.md#p10) · [Declaration contracts](declaration-checks.md) · [First programme](../MILESTONES.md)

[One command](../release/integrated.py) takes a commit, exports its source to an empty directory and runs every check of the first programme there. All results therefore refer to one tree.

```sh
lake exe cache get
python3 -B release/integrated.py REVISION --output NEW_DIRECTORY --jobs 2
```

Use Lean 4.37.0-rc1 with `leanchecker`, Agda, Rocq and `git` on the path. The [manifest](../release/toolchains.json) gives the pinned versions. The script installs nothing. The runner may be newer than the revision it replays. Its own SHA-256 is part of the record.

## Source

The export uses `git archive`. Each exported file is compared with its Git blob, so uncommitted edits and untracked files cannot enter. Only `.lake/packages` is linked from outside. Every package must be at the revision in `lake-manifest.json` and have no modified tracked file. The compiled mathlib files are taken from that link and are not rebuilt. After the last stage the script hashes the export again.

## Stages

| Stage | Checks | Requires |
|---|---|---|
| `python` | All unit tests | |
| `contracts` | Compile every Lean module, audit the declarations, compare kind, statement digest and axioms with the [five tables](../release/first), reject four altered fixtures | Lean |
| `metatheory` | Generated proofs for the TPW/1 corpus, linear algebra and complements, linked proofs, packed graphs, the common Lean corpus and `leanchecker`, with their altered inputs | `contracts`, `leanchecker` |
| `bridge` | R1 complement certificate interpreted in the integer shear model | `contracts` |
| `smooth` | The six chart certificates and the 17 [applications](../comparison/replay.py) for the solution comparison G3 | `contracts` |
| `calculus` | The 17 calculus and tangent certificates in the smooth model | `contracts` |
| `geometry` | The remaining [books](../gravity/geometry.py) of G1 and G2, from paths to source balance and the four-dimensional vacuum | `contracts` |
| `agda` | Portable fragment, elementary topos semantics, common corpus and altered inputs | `metatheory` |
| `rocq` | The same in Rocq, with its independent checker | `metatheory` |

The Lean modules are compiled once. Later stages read them through links and write generated modules to their own directories. The two host stages also compare their TPW/2 files with those checked by Lean. `--with-families` adds the solution families of the second programme, G4 and G5.

## Record

`NEW_DIRECTORY/report/record.json` contains the commit and tree, the SHA-256 of each input file, tool versions, package revisions, the result of each stage and one row for each public theorem in a generated Lean module. Definitions appear only in the complete tables.

```text
stage module declaration statement-SHA-256 axioms
```

The [inventory](../release/inventory.py) reads these rows from the compiled modules. The script also requires them to agree with the axiom lists printed during compilation. The complete tables, which also contain internal names, are `declarations.tsv` and `generated-STAGE.tsv` in the same directory. Their digests are in the record. For Agda and Rocq the record lists each checked module with the SHA-256 of its source.

| Status | Exit code | Meaning |
|---|---:|---|
| `PASS` | 0 | Every stage passed. |
| `FAIL` | 1 | A stage failed or the export changed during the run. |
| `INCOMPLETE` | 2 | A tool was absent, or a stage was not selected or was interrupted. |

An absent tool appears as `MISSING rocq`, for example. A stage passes only if its process succeeds and its final evidence file is present. A tool version different from the manifest is listed under `deviations` and on the status line.

## Recorded run

The [record](../release/integrated-e961cf4.json) covers [e961cf4](https://github.com/hora-algebra/ToposProof/commit/e961cf4d26b77f445accd62b6377993fe48e8119), tree `077b254fb3c069fa2e33155d44ae9b28c4e6a150`, with 780 input files. Its status is **`INCOMPLETE`** because Rocq was not installed. The other eight stages passed on macOS arm64.

| Stage | Result | Generated Lean modules | Public theorems in them |
|---|---|---:|---:|
| `python` | 189 tests | | |
| `contracts` | 8,638 contracts in 389 modules, 11,495 records | | |
| `metatheory` | 12 passes, 16 rejections | 18 | 173 |
| `bridge` | Shear replay | 1 | 3 |
| `smooth` | 6 chart goals, 17 applications | 25 | 44 |
| `calculus` | 17 certificates | 17 | 51 |
| `geometry` | 166 goals in 42 books | 662 | 490 |
| `agda` | 43 modules, 7 rejections | | |
| `rocq` | `MISSING rocq` | | |

The table of all static declarations has SHA-256 `403b4fbeb0b3cdceb78c8db340a0fd12ef677831a29db39c296152e6735de2a2`, equal to the [earlier declaration check](declaration-checks.md#reproduction). There are two version deviations. Python was 3.14.10 in place of 3.13.5, and Agda was 2.8.0.2 in place of 2.9.0. Lean had the pinned version and compiler commit.

The three solution equivalences are definitions in `ToposProof.Gravity.Jet.Applied`. Their rows are in `generated-smooth.tsv`, whose digest is in the record. Each uses `Classical.choice`, `Quot.sound` and `propext`.

| Equivalence | Statement SHA-256 |
|---|---|
| `solutions` | `7ab976daa580d151f342a8fe36030e7958d84e61b198f8024bfd4833a4c4b758` |
| `causal_solutions` | `7f5ddc0c79327e4ab2c0e24c4ac18d1725f95dd1f14b50edf949270faeb6b485` |
| `orientations` | `3324d7dd604e76db4d8a85804e99e7ce182ae1f4189564b199a437fcebd73993` |

## Boundary

Statement digests by declaration exist for Lean, where the inventory can read the compiled environment. For Agda and Rocq the unit of record is a checked source file. Agda runs with `--safe --without-K`, and Rocq reports its assumptions through `rocqchk` or `rocq check`. The digests detect a change of statement or axioms relative to a stored table. They do not show that a statement captures the intended mathematics.
