# MO469530 submission checklist

Prepared 2026-12-02. This is preparation advice, not permission to publish, a checker acceptance claim, or an independent community review of our own contribution.

## Authority actually read

No AGENTS.md or CLAUDE.md exists at the source repository root. Read the full local CONTRIBUTING_AGENTS.md, CONTRIBUTING.md, README.md, statements/README.md, proofs/README.md, VERIFY.md and NOTICE at local HEAD 4ec80d1bcd26fe27dce11e9aea23ea9ee5adbc4e. That checkout is from30November and is stale on batch handling. Its agent instructions point to the canonical live https://lefttosolve.com/join.txt. The current live protocol was downloaded and read fully; `current-join.txt`, SHA256694f0540f664eadc03f7813794150dc1346aa9f405009c64daec4da91764b73a.

Current protocol anchors:

- FORMALIZE, lines230–241: exact quantifiers/ranges/conventions; Mathlib definitions where available; exactly one intentional hole, main; no other theorem/proof; human translation review.
- Standalone dependency rule, lines142–148: an independently filed proof waits until its exact prerequisite statement/reduction lands on main; an early standalone proof is rejected permanently.
- SEVERAL FINISHED FILES? ONE BATCH, lines346–355: a proof may accompany its own statement/reduction in one `[batch]` PR; up to200 files; per-file checks; proof/reduction credit held until48hours old and statement unflagged.
- THE RULES THE CHECKER ENFORCES, lines285–302: pinned target type, allowed declarations/imports, no extra axioms/native_decide/sorry in proofs.

Also read the cached2December batch script captured during prior Nge preparation: exact Git blob fc84cc1819c33cc73c11090a8516f595f0b45484, SHA2568c4b74a516b18c94fcdf256ef95f781f9e55281aaa15b1d7c53f94bef17a4125, lines1–24. It explicitly checks statements before proofs and holds dependent credit. This agrees with the fresh live protocol. Attempts to retrieve selected current GitHub policy/checker files returned429; these failures are preserved in policy-fetch.json. They are not evidence of changed policy or current byte-identity.

PR183196 was inspected by metadata only. It is open and unmerged, head35fed5ddb1ee6f1f7cb0e0916434093d9e7b2cd8, base430e492d1fe388c2d9d4b291786bfd428e786a35. Its two-file Nge batch is a precedent for the chosen route, **not an acceptance or waiver**. The live protocol, rather than that PR's self-description, is the authority for batching.

## Concrete submission shape

- Prepare `statements/mo-469530.lean`: first import `Mathlib` or actual Mathlib modules; namespace `OMA.S_mo_469530`; complete pure definitions; exactly one `theorem main : <closed all-size claim> := by sorry`; no other theorem/lemma and no other hole. Use existing Mathlib definitions wherever they express the actual source objects.
- Prepare `proofs/mo-469530.lean`: first import `OMAStatements.S_mo_469530`; additional imports only Mathlib; helpers in this same file; exactly `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469530.main) := by ...`. Read the declaration's type, never use its hole-bearing value.
- Put the **full** all-size positive question in main. Let the proof instantiate n=4. A target about only three fixed matrices, the one n=4 product, an arbitrary operator model, or a bounded-degree F is not the source question.
- Choose either (a) one `[batch] ...` PR adding exactly these2files, or (b) a statement PR, human review and merge, then a separate proof PR. Under (a), do not open duplicate single-file PRs. The48-hour hold/source-review rules remain.
- Keep the project English exposition, supporting certificates, reviews and native workflow files in their project repository; include links in the PR body. They are not extra changed files in the LeftToSolve batch.

## Checker and version pins

The live join protocol still pins formal-conjectures commit9097e2f90e66d2f6244209cb1c07f7120d17ec53. Local data/catalog.json has that exact full commit. Its existing checkout's lean-toolchain is `leanprover/lean4:v4.33.1`; its lake-manifest pins Mathlib0df444a360eaa60ab8c11dca51a86af692955474. The native new project currently uses Lean4.36.0-rc2/Mathlib65d730f7150f21fdfa32f3e73a3f549c1f96a0e9. These are distinct environments.

- Preserve the native workflow. Make a minimal isolated compatibility port for the official statement/proof at the upstream pinned checker; do not silently replace the actual formal formula during porting.
- Once implementation is ready, use the current official trusted `tools/lint.py` and `tools/check.sh`/batch checker. Run on the actual two submission files, source-first for a batch, retaining verdicts/logs and exact hashes. No checks were run by this advice review.
- The statement should compile with its sole main placeholder. The completed disproof must recursively use only propext, Classical.choice and Quot.sound. No sorry/admit/axiom/native_decide or project-local import suppliers.
- Refresh exact upstream checker files and catalogue pin before final checking/submission once network retrieval is available. Current fresh GitHub fetches were rate-limited; the previously verified checker cache is historical evidence, not a fresh acceptance.
- Only official CI acceptance counts for LeftToSolve; local compiler success does not prove source fidelity or novelty. Human source/prior-work review still applies.

## Required source review before filing

- Match all n, all standard tableaux, both dominance covers, all polynomial P,Q and unrestricted polynomial F in the actual type-A degenerate affine Hecke algebra over C.
- Explain one declared conventional Young-idempotent formula; distinguish seminormal rather than silently conflate definitions.
- Retain Fan Zhou's authorship, exact MO link,19April2024 source date and CC BY-SA4.0 source-text attribution. Lean/code contribution is Apache2.0 under upstream NOTICE. Solver credit follows the actual GitHub author; do not present Fan Zhou as the counterexample author or erase his question credit.
- State the result as a negative answer to the displayed universal polynomial-collapse question. Do not claim a Koszulity classification, rational/localized obstruction, or worldwide novelty certified by a null catalogue status.
- Disclose the author's related2026 Jacobi-Trudi quotient/KLR nil-Koszul work and its different scope.
- Preserve the source's literal coinvariant-reduction error and disposition in the research record; it is not the basis of the disproof.

No PR, push, author contact, proof exploration, Lean build or modification outside submission-notes was performed by this review.
