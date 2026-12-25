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

`NEW_DIRECTORY/report/record.json` contains the commit and tree, the SHA-256 of each input file, tool versions, package revisions, the result of each stage and one row for each public theorem in a generated Lean module.

```text
stage module declaration statement-SHA-256 axioms
```

The [inventory](../release/inventory.py) reads these rows from the compiled modules. The script also requires them to agree with the axiom lists printed during compilation. The complete tables, including definitions and internal names, are `declarations.tsv` and `generated-STAGE.tsv` in the same directory. Their digests are in the record. For Agda and Rocq the record lists each checked module with the SHA-256 of its source.

| Status | Exit code | Meaning |
|---|---:|---|
| `PASS` | 0 | Every stage passed. |
| `FAIL` | 1 | A stage failed or the export changed during the run. |
| `INCOMPLETE` | 2 | A tool was absent, or a stage was not selected or was interrupted. |

An absent tool appears as `MISSING rocq`, for example. A stage passes only if its process succeeds and its final evidence file is present. A tool version different from the manifest is listed under `deviations` and on the status line.

## Boundary

Statement digests by declaration exist for Lean, where the inventory can read the compiled environment. For Agda and Rocq the unit of record is a checked source file. Agda runs with `--safe --without-K`, and Rocq reports its assumptions through `rocqchk` or `rocq check`. The digests detect a change of statement or axioms relative to a stored table. They do not show that a statement captures the intended mathematics.
