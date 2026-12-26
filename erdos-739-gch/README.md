# Erdős 739 under GCH

[Report](report/report-lean.pdf) · [Paper](paper/galvin-simultaneous-lean.pdf) · [Lean proof guide](lean/README.md) · [Verification](verification/README.md)

## What the proof establishes

Galvin's assertion says that for every graph G and every infinite cardinal κ below χ(G), some subgraph H of G has χ(H) = κ. A subgraph may omit vertices, edges or both.

The main Lean theorem, [`Erdos739.Direct.relativeConsistency`](lean/Erdos739/DirectConstruction.lean#L125), proves

> **Con(ZFC) → Con(ZFC + GCH + ¬Galvin).**

Assume ZFC is consistent. The proof constructs a model of ZFC + GCH containing a triangle-free graph on ω₂ with chromatic number ℵ₂. Every subgraph that admits an ℵ₁-colouring also admits a countable colouring. Hence **no subgraph has chromatic number ℵ₁**.

Under the same consistency assumption, [ZFC + GCH cannot prove Galvin's assertion](lean/Erdos739/DirectConstruction.lean#L129). All graphs, colourings and cardinals here are interpreted inside the model. The argument neither assumes GCH in Lean's ambient universe nor establishes the consistency of ZFC itself.

The [standalone Challenge](lean/Challenge.lean) states the implication in terms of the existence of models. The [Solution](lean/Solution.lean) proves that the two formulations are equivalent and applies the syntactic consistency theorem. See the [Comparator instructions](lean/README.md#standalone-challenge-and-comparator) to check the pair. The [Palomar metadata](lean/formalization.yaml) records the selected theorem, sources and review status.

GPT-6.3 Astra prepared the paper, report and Lean formalization. Ruth Wang, the project author and maintainer, provided general guidelines.

## Where to find the argument

The [paper](paper/galvin-simultaneous-lean.pdf) and [report](report/report-lean.pdf) share a numbering scheme for Lean references (L1–L16). In the paper, select a label to jump to the index on the last two pages. Select the corresponding heading to return to the argument. After cloning the repository, open [`paper/lean-index.html`](paper/lean-index.html) in a browser to read all 60 declarations in context, even offline.

| Result | Lean source |
| --- | --- |
| L1 · The assertion and its first-order interpretation | [Statement](lean/Erdos739/Statement.lean#L65) and [Interpretation](lean/Erdos739/Interpretation.lean#L57) |
| L2 · Theorem 1 and the countermodel | [Two forcing stages](lean/Erdos739/TheoremOne.lean#L46) and [realization of the generics](lean/Erdos739/TheoremOne.lean#L72) |
| L3–L14 · The graph and the colouring argument | [Proof guide by section](lean/README.md#proofs-from-the-draft) |
| L15 · The chromatic gap and Corollary 7 | [GenericGap](lean/Erdos739/GenericGap.lean#L53) and [Bounded](lean/Erdos739/Bounded.lean#L97) |
| L16 · The consistency implication | [Definition](lean/Erdos739/Statement.lean#L74) and [proof](lean/Erdos739/DirectConstruction.lean#L125) |

The Lean proof of Theorem 1 starts from an externally countable model of ZFC + GCH. The two stages preserve GCH, ground cardinals and cofinalities. Corollary 7 gives another way to guarantee countable colourability. At each vertex, it suffices to retain a bounded set of earlier neighbours. The bound may vary with the vertex.

The formalization covers the argument through Corollary 7. The positive direction in the constructible universe L and the paper's Theorems 8 and 9 lie outside its scope.

## Checking the result

Choose the check you need and run it from `erdos-739-gch/`.

| Command | What it checks |
| --- | --- |
| `./verification/verify.sh --checksums` | Compares the source and saved proof files with the recorded SHA-256 hashes. |
| `./verification/verify.sh` | Checks the hashes, then replays the saved proof with Lean and Nanoda. See [required tools](verification/README.md). |
| `./lean/check.sh` | Rebuilds the pinned Lean project and runs [Check.lean](lean/Check.lean). See [build instructions](lean/README.md#verification). |
| `./lean/check.sh --replay` | Also exports the rebuilt proofs and runs both checkers on the new export. |

To check the document references, run `python3 verification/check_refs.py` with `pypdf` installed. To regenerate the HTML index from [the reference table](paper/references.tsv) and the Lean files, run `python3 paper/index.py`. Both commands work from a clone without the local LaTeX sources.
