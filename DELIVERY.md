# MO469530 delivery report

The displayed universal polynomial-collapse question has a complete negative answer at four strands. The nine-page English paper gives the parabolic degree obstruction in Ian Xiao's evaluated string-diagram language, and an independent all-degree finite certificate. Normalized row-column and seminormal conventions are handled separately.

- [Published PDF](https://getcurious.cc/downloads/young-idempotent-polynomial-obstruction.pdf)
- [English LaTeX](english/young-idempotent-polynomial-obstruction.tex)
- [AI assistance credit](AI_DISCLOSURE.md) and [title-page update receipt](english-source-review/ai-credit-title-update.json)
- [Native proof graph](proof-graph.json) and [final built-library axiom audit](evidence/final-library-axioms.log)
- [Standalone upstream proof and exact-byte verification](submission/compat4.33/VERIFIED.json)
- [Source fidelity](submission/notes/source-fidelity.md)
- [Consulted-literature findings, corrections, and dismissed finding](docs/consulted-source-findings.md)

Lean verification, the complete twenty-module Lake build, and final artifact/axiom audits passed on Lean 4.36.0-rc2. The exact upstream statement and disproof passed the trusted local checker on Lean 4.33.1. Only `propext`, `Classical.choice`, and `Quot.sound` occur in the completed proofs. The LeftToSolve statement has its mandated single intentional placeholder; the disproof refers only to its type.

The source-status assessment found no posted answer or prior full resolution; fresh pre-submission checks again found zero MathOverflow answers and no matching open PR. This is not a claim about unpublished work. The source's unspecified Koszulity motivation is outside the displayed polynomial-existence question solved here.

All English, Lean, source/review/verification evidence, and publication records are in this standalone public project on `main`. The site publication was checked against the frozen PDF hash.

PR creation initially encountered repeated GitHub API errors. See [current PR status](submission/upstream/pr-status.json) and [bounded automatic retry](submission/README.md). A submitted PR and upstream CI/human acceptance are distinct statuses; neither is inferred from a local check.
