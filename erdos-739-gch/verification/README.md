# Check the saved Lean proof

[`theorem-one.export.gz`](theorem-one.export.gz) contains the proof terms for the eight results selected in [`lean/replay.sh`](../lean/replay.sh) and all their transitive dependencies. You can check the result without building the project or installing YesMetaZFC.

## Replay

Run the following command from `erdos-739-gch/` with `gzip`, `sha256sum` or `shasum`, a Lean 4.36.0 `leanchecker` supporting `--from-export`, and `nanoda_bin` on your `PATH`.

```sh
./verification/verify.sh
```

The script verifies the [checksums](SHA256SUMS) and unpacks the proof into a temporary directory. Both checkers read the same file (about 131 MiB). The script removes it on exit.

- Lean's kernel checks the exported declarations in a fresh environment.
- Nanoda checks them independently. The [configuration](nanoda.json) rejects axioms other than `propext`, `Classical.choice` and `Quot.sound`. It suppresses proof bodies only in the printed output.

The [replay log](checker.log) shows that Lean accepted the export and Nanoda checked all 12,327 declarations without errors. The [sandboxed Comparator log](comparator.log) records a separate check of the Challenge against the Solution with all six kernels. The [source build log](checked.txt) records the compilation and axiom reports. For a new export from source, see the [Lean build instructions](../lean/README.md#verification).

## File integrity and references

`./verification/verify.sh --checksums` requires only a SHA-256 tool. This checks the files against the recorded snapshot. To check the proof itself, run the replay.

`python3 verification/check_refs.py` also compares the uncompressed export with the hash in the replay log and checks the HTML source index and both PDFs against the Lean references. It requires Python and `pypdf`. Neither command requires TeX.

## Third-party material

The exported declarations include dependencies from [Lean 4.36.0](Lean/LICENSE) and a [module port](../lean/vendor/YesMetaZFC/README.md) of [YesMetaZFC at fdf328e5](https://github.com/lanxinge/YesMetaZFC/tree/fdf328e5e071457225cbe981b98f7091b7e341b5). The [YesMetaZFC license](YesMetaZFC/LICENSE) and [notice](YesMetaZFC/NOTICE) are included here. The original graph construction and relative consistency proof are in [`lean/Erdos739/`](../lean/Erdos739/).
