# Cyclic spanning compatibility helper

`CyclicCommutantSpanning.lean` is an extraction of the checked native module `Proofs/CyclicCommutantSpanning.lean`. Its theorem type and proof are byte-identical to that source. `cyclic-extraction.json` records both hashes and the two compatibility-only edits: the old Complex import path and a scoped numeric heartbeat option.

The theorem takes an actual complex basis indexed by `Fin 2 × Fin 3 × Fin 4`, four commuting endomorphisms, and the 24 cyclic basis identities. It proves that every element of their generated complex subalgebra is a linear combination of the 24 indicated monomial operators. No polynomial degree bound or quotient-basis theorem is assumed.

Run `python3 helpers/check-cyclic.py` from the compatibility package root to compile and audit using the pinned Lean 4.33.1 / Mathlib 0df444a cache. The driver acquires the project compile lock, places the timeout inside the acquired slot, and invokes Lean with `-j1`. It performs no upstream build and grants no native proof credit.

All generated helper files stay in this directory. To import `helpers.CyclicCommutantSpanning`, include the compatibility package root in `LEAN_PATH`, in addition to the prebuilt Mathlib/library paths. The receiving compatibility worker may instead copy the checked olean to the corresponding normal build-library path.

The separate audit source contains only the import and `#print axioms`; it is not intended for the official one-file proof. Compilation and recursive-axiom status are recorded in `cyclic-verification.json` only after both checks succeed.
