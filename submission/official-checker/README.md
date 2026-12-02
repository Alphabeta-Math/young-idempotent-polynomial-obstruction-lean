# Isolated local official checker

This runner checks the exact frozen `../StatementCandidate.lean` copy at
`statements/mo-469530.lean`. It does not change the shared Open Math Agents or
Formal Conjectures checkouts. `provenance.json` records the source hashes and pins.

The checker and lint bytes are copied unchanged from the previously authenticated
cache. Their identity was checked against upstream commit
`c18e30531e28f7aa093a86eeea84eb3cab5055f9` on 2026-12-02. This is a historical
identity bound, not a fresh upstream check. Companion files come from the locally
available upstream `b19f4939a2a43b75b6d14d27b0a2d2d1706ed818` Git objects.

`runtime/` and `data` are ignored. Runtime data are byte-for-byte snapshots of the
existing catalogue files, with hashes in `provenance.json`; they are not included
as a new catalogue. Runtime Formal Conjectures has private Git metadata, a detached
HEAD at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and just the exact pinned
`lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` root files. Its objects
are read through an alternate to the existing local repository. An ordinary local
shared clone could not traverse unrelated missing partial-clone objects; no
network fetch was retried. The matching prebuilt package directory is symlinked;
no shared root build directory is linked or changed. A symlink is not a read-only
filesystem mount: the reused package cache is treated as read-only by this runner.

Lean is 4.33.1 and Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`.
The resource-only `runtime/bin/lake` wrapper adds `-j1` to `lake env lean`,
delegating to that pinned toolchain. The trusted checker remains byte-identical
and supplies `-DautoImplicit=false -DrelaxedAutoImplicit=false` itself.

After the owner releases the exclusive native build, run from this directory:

```sh
python3 prepare-runtime.py
python3 run-statement.py
```

The runner verifies source hashes/pins, takes the project shared compiler lock,
and starts its timeout inside that lock. It runs the normal official lint path,
not an injected lint result. No upstream build occurs for this Mathlib-only
statement. Receipts distinguish local acceptance of the intentional-hole
statement from a checked proof and from remote CI/human statement review.

The recorded statement run accepted the exact source on 2026-12-02T15:43:32Z
(exit 0, 11.14 seconds). See `receipts/statement-verdict.json` and
`receipts/statement-check-receipt.json`. The compiler log is embedded in the
verdict: it reports one unused-variable warning and the required intentional
statement `sorry`, with `sorryAx` alongside the standard axioms. No actual proof
is certified by this statement run.

## Completed disproof check

The corrected flat proof at `proofs/mo-469530.lean`, SHA-256
`1120b6e20fe00504d2871544077a5fa5b32a0f78edeb6588c412a752a344edca`,
passed trusted lint, actual Lean compilation, and recursive axiom audit on
2026-12-02T16:04:55Z (exit 0, 37.12 seconds). Its target is exactly
`¬ (type_of% @OMA.S_mo_469530.main)`. The only axioms are `propext`,
`Classical.choice`, and `Quot.sound`; the imported intentional statement hole
is absent from the final proof dependencies. See `receipts/proof-verdict.json`
and `receipts/proof-check-receipt.json`; `../compat4.33/VERIFIED.json` binds
those receipts to the exact final source. `run-proof.py` reproduces the check.

The initial format-only lint rejection at source `4bf2277c…` is retained in
`receipts/pre-format-4bf2277c-*`. No Lean compiler ran for that rejected input.
The subsequent fix expanded local notation and scoped numeric resource options;
it did not change the mathematical definitions, statement, or proof logic.

The newer upstream head metadata was obtainable, but selected script-content
requests returned HTTP429. No new checker bytes were fetched or assumed, and
no endpoints were retried by this runner. Acceptance remains a local execution
of the exact historically authenticated scripts, distinct from remote CI.
