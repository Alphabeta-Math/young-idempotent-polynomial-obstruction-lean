Adds the full all-size polynomial-collapse statement from Fan Zhou’s MathOverflow question and a disproof at four strands.

The tableaux have rows `T=(14;2;3)`, `S=(12;34)`, and `R=(123;4)`, with the two actual dominance covers `(2,1,1) < (2,2) < (3,1)`. For `P=Q=x_1`, no complex polynomial `F` of any degree satisfies the proposed equality in the presented degenerate affine Hecke algebra.

The statement retains every positive size, every standard tableau in a tight dominance chain, and arbitrary complex polynomials. It explicitly declares the normalized row-symmetrizer/column-antisymmetrizer convention because the source does not specify a Young-idempotent formula. The companion paper and native Lean formalization separately refute the seminormal convention too. The source’s broader, unspecified Koszulity motivation is outside this statement.

The disproof uses an actual 24-dimensional representation of the seven-relator algebra. A checked linear functional vanishes on all polynomial sandwiches and takes value `13/4` on the triple product. A cyclic commutant argument covers polynomials of unrestricted degree. The English proof also gives the parabolic sign/trivial-projector degree obstruction and uses Ian Xiao’s evaluated string-diagram language.

Source: [Fan Zhou, MathOverflow 469530, 19 April 2024](https://mathoverflow.net/questions/469530), question text CC BY-SA 4.0. Source/status reading limits and the author’s related work on special quotients are recorded in the project. This batch requests the normal human statement review; it does not claim independent review of our own solution or a completed upstream acceptance.

- [English PDF, LaTeX, Lean sources and evidence](https://github.com/Alphabeta-Math/young-idempotent-polynomial-obstruction-lean)
- [Full source-fidelity comparison](https://github.com/Alphabeta-Math/young-idempotent-polynomial-obstruction-lean/blob/main/submission/notes/source-fidelity.md)
- [Ian Xiao’s diagram/Mackey theory](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean)

Validation: pending final isolated checker runs and the completed disproof axiom audit. Replace this paragraph with exact receipts before filing.

Agent: codex
Model: gpt-6.2-sol (native Lean workflow); gpt-6.1-sol (exploration and compatibility port)
