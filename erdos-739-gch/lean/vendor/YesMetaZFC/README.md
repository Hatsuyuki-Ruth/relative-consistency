# YesMetaZFC module port for Erdős 739

This directory contains the 684 Lean source files used by the proof, taken from [lanxinge/YesMetaZFC at fdf328e5](https://github.com/lanxinge/YesMetaZFC/tree/fdf328e5e071457225cbe981b98f7091b7e341b5). The upstream source is licensed under [Apache-2.0](LICENSE). See the original [NOTICE](NOTICE) for attribution.

GPT-6.3 Astra ported the modules imported by the Solution, directly or indirectly, to Lean 4.36.0. The standalone Challenge uses only Lean core. Lake uses a relative path to build this copy from source. The port omits the upstream release cache and separate native precompilation target. Each build keeps its own compiled files.

## Changes from the pinned revision

- Every source file uses the module system. Public imports, exposed definitions and explicit meta sections make definitions and tactic implementations available at the correct phase. Additional core imports supply APIs previously reached through transitive imports.
- Generated terms can refer to the helper declarations they use. The predicate elaborator exposes definition bodies. The Lean kernel checks the proofs. The submitted theorem uses no additional axioms from the library.
- The former private predicates in `Ord.Code.Pair` and `Card.Cofinality.Countable` use the prefixes `Oc_pair_less` and `Cc_cof_step` to avoid collisions.
- In `InnerModel.Rudimentary.Bounded`, both guards use the recursor for the same six constructors. In `Internal.FiniteRecordRelative`, the indices 0 and 1 are explicit elements of `Fin 2`. Both changes avoid references to private compiler-generated declarations.

For a source comparison, use the same paths under the upstream `YesMetaZFC/` directory. The parent project's [checksum list](../../../verification/SHA256SUMS) covers the port. The [proof guide](../../README.md) gives the build and comparison commands.
