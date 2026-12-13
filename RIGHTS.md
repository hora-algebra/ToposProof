# Rights and provenance

No project-wide reuse license has been granted in this snapshot. Public visibility permits viewing and forking under the applicable [GitHub Terms of Service](https://docs.github.com/en/site-policy/github-terms/github-terms-of-service). No additional permission is offered here. Applicable statutory exceptions and any existing third-party rights remain in effect. No claim is made about copyright eligibility of AI-generated material.

A human proposed the research direction. OpenAI models generated the formal development and documentation. The Git author label identifies the project. No human authorship, understanding, review or endorsement is claimed. Machine verification is limited to the formal statements and assumptions.

## Dependencies

The repository contains project sources and a [dependency manifest](lake-manifest.json). Dependency sources, compiled caches and third-party papers are excluded. Consult the upstream notices at the pinned revisions when using or distributing dependencies.

- [Lean 4](https://github.com/leanprover/lean4/tree/v4.37.0-rc1) core and [mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) use Apache-2.0.
- Qq, aesop, batteries, LeanSearchClient, importGraph, plausible and proofwidgets have Apache-2.0 license files. Cli has an MIT license file.

For the [0.1.0 replay](docs/release.md), the additional tools are external executables. No third-party compiler, library implementation or documentation is bundled.

- [CPython 3.13.5](https://github.com/python/cpython/blob/v3.13.5/LICENSE) and its standard library use the PSF license with additional notices for incorporated software.
- [Agda 2.9.0](https://github.com/agda/agda/blob/v2.9.0/LICENSE) uses the MIT license.
- [Rocq 9.2.0](https://github.com/rocq-prover/rocq/blob/V9.2.0/LICENSE) ships LGPL 2.1 terms. The [OCaml 5.5.2 core](https://github.com/ocaml/ocaml/blob/5.5.2/LICENSE) includes a linking exception to LGPL 2.1. Check the relevant package copyright files for component-specific terms.

## Mathematical context

- Anders Kock, *Synthetic Differential Geometry*, 2nd ed., I.1, for the Kock–Lawvere axiom.
- [H.-J. Schmidt](https://arxiv.org/abs/gr-qc/9404037) for the boost argument in the study of wave invariants.
- [Cahen and Wallach](https://doi.org/10.1090/S0002-9904-1970-12448-X) and [Kath and Olbrich, §2.1](https://arxiv.org/abs/1501.01474) for real symmetric spaces and their classification.
- [Brasca and Clemente](https://arxiv.org/abs/2603.17457) for related formal work.
