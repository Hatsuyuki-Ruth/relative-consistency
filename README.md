# Relative consistency

This repository collects relative consistency results in set theory. Each project includes a paper, a short report and a Lean proof with a pinned toolchain and dependencies.

## Erdős 739 under GCH

[`erdos-739-gch`](erdos-739-gch/) proves **Con(ZFC) → Con(ZFC + GCH + ¬Galvin)**.

Galvin asked whether every infinite cardinal below the chromatic number of a graph occurs as the chromatic number of a subgraph. If ZFC is consistent, there is a model of ZFC in which the generalized continuum hypothesis (GCH) holds and Galvin’s assertion fails. In that model a triangle-free graph needs ℵ₂ colours, yet no subgraph needs exactly ℵ₁.

GPT-6.3 Astra prepared the manuscript, report, and Lean formalization.

Start with the [two-page report](erdos-739-gch/report/report-lean.pdf), read the [paper](erdos-739-gch/paper/galvin-simultaneous-lean.pdf), or go directly to the [Lean theorem](erdos-739-gch/lean/Erdos739/DirectConstruction.lean#L125). The [project guide](erdos-739-gch/README.md) describes the scope of the formalization.

## File structure

Each top-level project directory uses the same layout.

| Path | Contents |
| --- | --- |
| `README.md` | Precise statement, scope and entry points into the proof |
| `report/` | Short PDF explaining the result and the main idea |
| `paper/` | Research paper (PDF), offline Lean source index and reference table |
| `lean/` | Editable Lean proofs, vendored dependencies, pinned Lake project and build scripts |
| `verification/` | Exported proof terms, checksums, checker configuration and logs |

Edit and rebuild proofs in `lean/`. To check a saved proof without rebuilding its dependencies, use `verification/`. The PDFs are tracked in Git. The local LaTeX sources under `paper/tex/` and `report/tex/` are ignored.

## License

Copyright © 2026 Ruth Wang.

The original Lean code, papers, reports and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`). The [third-party licenses and notices](erdos-739-gch/verification/README.md#third-party-material) accompany the exported proof.
