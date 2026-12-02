# A parabolic obstruction to polynomial collapse between Young idempotents

A complete negative answer to the universal polynomial-existence question in [MathOverflow469530](https://mathoverflow.net/questions/469530), listed as [LeftToSolve mo-469530](https://lefttosolve.com/p/mo-469530). The four-strand counterexample satisfies a saturated dominance chain and works separately for normalized row-column and seminormal Young idempotents.

[Published English PDF](https://getcurious.cc/downloads/young-idempotent-polynomial-obstruction.pdf) · [Repository PDF](english/young-idempotent-polynomial-obstruction.pdf) · [LaTeX source](english/young-idempotent-polynomial-obstruction.tex) · [Exact certificate reproduction](english/README.md) · [Original-source and status assessment](evidence/target-selection/ASSESSMENT.md)

The paper uses Ian Xiao’s evaluated string-diagram language and the sign/trivial projectors for the parabolic subgroup S3⊂S4. It distinguishes eligible group labels from explicitly defined polynomial Hecke decorations. This answers the displayed polynomial-collapse question; the source author’s unspecified Koszulity motivation is separate.

The nine-page English proof and exact rational certificates are complete. All 20 native Lean endpoints passed two independent translation reviews, compilation, and recursive axiom audits permitting only `propext`, `Classical.choice`, and `Quot.sound`. The continuing Step 4 coordinator verified the actual compiled proof links. The complete graph, source provenance, reviews, and compiler receipts are retained in this repository.

Only the main branch is used. Lean and Mathlib are pinned; the applicable owner diagram core is source-pinned with an existing compiled artifact archive and a successful import/axiom audit. Staging an upstream artifact is not native endpoint proof credit.

[Consulted-source findings and corrections](docs/consulted-source-findings.md) include exact source locations, evidence, dispositions, and the retained dismissed finding.

[Delivery report](DELIVERY.md) includes the standalone LeftToSolve compatibility proof, exact checker receipts, and current submission status.

**AI-use disclosure.** OpenAI Codex, with GPT-6.2 Sol and GPT-6.1 Sol agents, was used substantially for problem and literature screening, proof exploration, counterexample testing, manuscript drafting and editing, Lean translation and proof development, and review by AI. Reused mathematical results and Lean proofs are attributed separately. The repository records exact sources, compilation results, and axiom audits. Lean kernel acceptance applies to the recorded formal statements; it does not by itself establish their fidelity to the original question, the correctness of every English argument, novelty, or independent human peer review. [Disclosure](AI_DISCLOSURE.md).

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
