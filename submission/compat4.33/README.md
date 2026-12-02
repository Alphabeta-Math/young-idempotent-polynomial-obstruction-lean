# Official Lean4.33 compatibility proof

`OfficialDisproofCandidate.lean` proves `OMA.disproof : ¬ OMA.S_mo_469530.Crc` on Lean4.33.1 with Mathlib pinned to `0df444a360eaa60ab8c11dca51a86af692955474`. The exact final file passed the trusted official checker, and its recursive axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. Current source and receipt bindings, including the preserved earlier local checks, are in `VERIFIED.json`.

The positive statement retains every positive size, standard tableau, two dominance covers, normalized row-column Young symmetrizers, and arbitrary complex polynomials P,Q,F. The disproof uses n4 and P=Q=x1. It builds a genuine representation of the displayed seven-relator degenerate affine Hecke algebra, proves an all-degree complex polynomial spanning lemma, and applies the exact integer separating certificate. It imports only the standard problem module and focused Mathlib modules. TauCeti, PBW and a coinvariant-basis supplier are not dependencies of this compatibility proof. The separate native article workflow retains its own full set of obligations.

From a fresh clone with elan installed, run in this directory:

```sh
lake update
lake exe cache get
lake build
lake env lean -j1 Audit.lean
```

`lean-toolchain`, `lakefile.toml` and `lake-manifest.json` fix the checked compiler/Mathlib dependency. `lake update` resolves the exact declared Mathlib commit; retain the supplied manifest for the checked transitive pins. `lake exe cache get` retrieves the matching Mathlib artifacts before the local build. The default target is only `OfficialDisproofCandidate`; its standard statement dependency is in the `OMAStatements` library. Modular port-development files are outside the default library targets. The existing local `.lake/packages` symlink was used only to read an already populated official cache and is ignored, together with local compiled artifacts; a fresh clone does not require that symlink or any owner repository.

The supplied problem module is the frozen `submission/StatementCandidate.lean`, copied byte-for-byte under `OMAStatements/S_mo_469530.lean`. Its `main` is the intentional upstream problem placeholder. `OMA.disproof` does not use that proof term, as confirmed by the final recursive audit. The statement is definitionally connected to the verified native all-size Crc by the separate native connection receipt under `submission/notes/`.

`assembly-manifest.json` records the local source pieces concatenated into the single flat proof. `provenance.json` binds those pieces to the verified native matrix/certificate proof and records the small older-Mathlib API adaptations. `receipts/` preserves all local compilation attempts and the final successful checks. These are compatibility receipts, not native workflow proof credit. No upstream build, publication, commit or PR was performed by this port.
