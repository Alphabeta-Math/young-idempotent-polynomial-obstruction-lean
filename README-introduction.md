## AI usage disclaimer

All proof ideas are generated with the assistance of Codex and GPT-6.1 Sol, using theories developed in [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).

**✓ Lean verified**: native Steps 2–4; all 20 endpoints.

A complete negative answer to the universal polynomial-existence question in [MathOverflow469530](https://mathoverflow.net/questions/469530), listed as [LeftToSolve mo-469530](https://lefttosolve.com/p/mo-469530). The four-strand counterexample satisfies a saturated dominance chain and works separately for normalized row-column and seminormal Young idempotents.

[Published English PDF](https://getcurious.cc/downloads/young-idempotent-polynomial-obstruction.pdf) · [Repository PDF](english/young-idempotent-polynomial-obstruction.pdf) · [LaTeX source](english/young-idempotent-polynomial-obstruction.tex) · [Exact certificate reproduction](english/README.md) · [Original-source and status assessment](evidence/target-selection/ASSESSMENT.md)

The paper uses Ian Xiao’s evaluated string-diagram language and the sign/trivial projectors for the parabolic subgroup S3⊂S4. It distinguishes eligible group labels from explicitly defined polynomial Hecke decorations. This answers the displayed polynomial-collapse question; the source author’s unspecified Koszulity motivation is separate.

The nine-page English proof and exact rational certificates are complete. All 20 native Lean endpoints passed two independent translation reviews, compilation, and recursive axiom audits permitting only `propext`, `Classical.choice`, and `Quot.sound`. The continuing Step 4 coordinator verified the actual compiled proof links. The complete graph, source provenance, reviews, and compiler receipts are retained in this repository.

Only the main branch is used. Lean and Mathlib are pinned; the applicable owner diagram core is source-pinned with an existing compiled artifact archive and a successful import/axiom audit. Staging an upstream artifact is not native endpoint proof credit.

[Consulted-source findings and corrections](docs/consulted-source-findings.md) include exact source locations, evidence, dispositions, and the retained dismissed finding.

[Delivery report](DELIVERY.md) includes the standalone LeftToSolve compatibility proof, exact checker receipts, and current submission status.

Prepared with assistance from Codex and GPT-6.1 Sol.
