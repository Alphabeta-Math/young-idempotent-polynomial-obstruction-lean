# A parabolic obstruction to polynomial collapse between Young idempotents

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

## Dependency overview

20 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  FailureForNormalizedRowColumnIdempotents["Failure for normalized row-column<br/>idempotents"]
  ParabolicSandwichFactorization["Exact parabolic sandwich<br/>factorization"]
  ParabolicSandwichDegreeGap["PBW degree gap for row-column<br/>polynomial sandwiches"]
  RowColumnTripleProductDegree["Exact PBW degree and leading<br/>coefficient of the row-column<br/>triple product"]
  EvaluatedRegularModuleNoncollapse["Noncollapse of the evaluated<br/>regular-module maps"]
  CoinvariantModel["The coinvariant model"]
  CyclicCommutantSpanning["Cyclic commutant spanning"]
  RowColumnSeparatingCertificate["The row-column certificate"]
  FailureForSeminormalIdempotents["Failure for seminormal<br/>idempotents"]
  SeminormalSeparatingCertificate["The seminormal separating<br/>certificate"]
  FailureOfSymmetricIdealReduction["Failure of reduction modulo the<br/>positive-degree symmetric ideal"]
  ThreeStrandExamplesVanish["Vanishing of the three-strand<br/>examples"]
  PolynomialCollapseOverTheCentre["A finite method over the centre"]
  SymmetricGroupCoxeterPresentation["The symmetric group has the<br/>adjacent-transposition Coxeter<br/>presentation"]
  DegenerateAffineHeckeAlgebra["The presentation of the complex<br/>degenerate affine Hecke algebra"]
  StandardYoungTableau["Standard Young tableaux"]
  DominanceOnPartitions["Dominance order on partitions"]
  TableauRowColumnStabilizers["Row and column stabilizers of a<br/>tableau"]
  SeminormalTableauProjector["The recursive Jucys–Murphy<br/>tableau projector"]
  DegenerateAffineHeckePBW["Ordered monomials form a basis of<br/>the degenerate affine Hecke<br/>algebra"]
  RowColumnSeparatingCertificate --> FailureForNormalizedRowColumnIdempotents
  TableauRowColumnStabilizers --> ParabolicSandwichFactorization
  DegenerateAffineHeckePBW --> ParabolicSandwichFactorization
  ParabolicSandwichFactorization --> ParabolicSandwichDegreeGap
  ParabolicSandwichDegreeGap --> RowColumnTripleProductDegree
  DominanceOnPartitions --> RowColumnTripleProductDegree
  FailureForNormalizedRowColumnIdempotents --> EvaluatedRegularModuleNoncollapse
  ParabolicSandwichFactorization --> EvaluatedRegularModuleNoncollapse
  DegenerateAffineHeckeAlgebra --> CoinvariantModel
  CoinvariantModel --> RowColumnSeparatingCertificate
  CyclicCommutantSpanning --> RowColumnSeparatingCertificate
  DominanceOnPartitions --> RowColumnSeparatingCertificate
  TableauRowColumnStabilizers --> RowColumnSeparatingCertificate
  SeminormalSeparatingCertificate --> FailureForSeminormalIdempotents
  DominanceOnPartitions --> FailureForSeminormalIdempotents
  CoinvariantModel --> SeminormalSeparatingCertificate
  CyclicCommutantSpanning --> SeminormalSeparatingCertificate
  SeminormalTableauProjector --> SeminormalSeparatingCertificate
  DominanceOnPartitions --> FailureOfSymmetricIdealReduction
  TableauRowColumnStabilizers --> FailureOfSymmetricIdealReduction
  DegenerateAffineHeckePBW --> FailureOfSymmetricIdealReduction
  DegenerateAffineHeckePBW --> ThreeStrandExamplesVanish
  DegenerateAffineHeckePBW --> PolynomialCollapseOverTheCentre
  SymmetricGroupCoxeterPresentation --> DegenerateAffineHeckeAlgebra
  StandardYoungTableau --> TableauRowColumnStabilizers
  StandardYoungTableau --> SeminormalTableauProjector
  DegenerateAffineHeckeAlgebra --> DegenerateAffineHeckePBW
```

[Proof dependency graph](proof-graph.json) includes exact Lean suppliers and coverage.

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- Proofs/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.

## English disclosure revision

The [editorial revision receipt](publication/ai-usage-disclaimer/citation-revision.json) records the current PDF and source hashes. The mathematical bodies and all tracked Lean sources are unchanged. Earlier review, build and publication hashes describe their historical snapshots.
