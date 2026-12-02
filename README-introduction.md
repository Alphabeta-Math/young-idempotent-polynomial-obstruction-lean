A complete negative answer to the universal polynomial-existence question in [MathOverflow469530](https://mathoverflow.net/questions/469530), listed as [LeftToSolve mo-469530](https://lefttosolve.com/p/mo-469530). The four-strand counterexample satisfies a saturated dominance chain and works separately for normalized row-column and seminormal Young idempotents.

[Published English PDF](https://getcurious.cc/downloads/young-idempotent-polynomial-obstruction.pdf) · [Repository PDF](english/young-idempotent-polynomial-obstruction.pdf) · [LaTeX source](english/young-idempotent-polynomial-obstruction.tex) · [Exact certificate reproduction](english/README.md) · [Original-source and status assessment](evidence/target-selection/ASSESSMENT.md)

The paper uses Ian Xiao’s evaluated string-diagram language and the sign/trivial projectors for the parabolic subgroup S3⊂S4. It distinguishes eligible group labels from explicitly defined polynomial Hecke decorations. This answers the displayed polynomial-collapse question; the source author’s unspecified Koszulity motivation is separate.

The nine-page English proof and exact rational certificates are complete. All 20 native Lean endpoints passed two independent translation reviews, compilation, and recursive axiom audits permitting only `propext`, `Classical.choice`, and `Quot.sound`. The continuing Step 4 coordinator verified the actual compiled proof links. The complete graph, source provenance, reviews, and compiler receipts are retained in this repository.

Only the main branch is used. Lean and Mathlib are pinned; the applicable owner diagram core is source-pinned with an existing compiled artifact archive and a successful import/axiom audit. Staging an upstream artifact is not native endpoint proof credit.

[Consulted-source findings and corrections](docs/consulted-source-findings.md) include exact source locations, evidence, dispositions, and the retained dismissed finding.

[Delivery report](DELIVERY.md) includes the standalone LeftToSolve compatibility proof, exact checker receipts, and current submission status.

**AI-use disclosure.** OpenAI Codex, with GPT-6.2 Sol and GPT-6.1 Sol agents, was used substantially for problem and literature screening, proof exploration, counterexample testing, manuscript drafting and editing, Lean translation and proof development, and review by AI. Reused mathematical results and Lean proofs are attributed separately. The repository records exact sources, compilation results, and axiom audits. Lean kernel acceptance applies to the recorded formal statements; it does not by itself establish their fidelity to the original question, the correctness of every English argument, novelty, or independent human peer review. [Disclosure](AI_DISCLOSURE.md).
