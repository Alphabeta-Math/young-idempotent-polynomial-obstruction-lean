# Full dependency graph

Every active planned endpoint and its immediate dependencies. [Exact proof suppliers and verification](proof-graph.json).

```mermaid
graph TD
  FailureForNormalizedRowColumnIdempotents["FailureForNormalizedRowColumnIdempotents"]
  RowColumnSeparatingCertificate --> FailureForNormalizedRowColumnIdempotents
  DegenerateAffineHeckeAlgebra --> FailureForNormalizedRowColumnIdempotents
  DominanceOnPartitions --> FailureForNormalizedRowColumnIdempotents
  TableauRowColumnStabilizers --> FailureForNormalizedRowColumnIdempotents
  ParabolicSandwichFactorization["ParabolicSandwichFactorization"]
  DegenerateAffineHeckePBW --> ParabolicSandwichFactorization
  TableauRowColumnStabilizers --> ParabolicSandwichFactorization
  ParabolicSandwichDegreeGap["ParabolicSandwichDegreeGap"]
  ParabolicSandwichFactorization --> ParabolicSandwichDegreeGap
  DegenerateAffineHeckePBW --> ParabolicSandwichDegreeGap
  RowColumnTripleProductDegree["RowColumnTripleProductDegree"]
  ParabolicSandwichFactorization --> RowColumnTripleProductDegree
  ParabolicSandwichDegreeGap --> RowColumnTripleProductDegree
  DegenerateAffineHeckePBW --> RowColumnTripleProductDegree
  DominanceOnPartitions --> RowColumnTripleProductDegree
  EvaluatedRegularModuleNoncollapse["EvaluatedRegularModuleNoncollapse"]
  FailureForNormalizedRowColumnIdempotents --> EvaluatedRegularModuleNoncollapse
  ParabolicSandwichFactorization --> EvaluatedRegularModuleNoncollapse
  CoinvariantModel["CoinvariantModel"]
  DegenerateAffineHeckeAlgebra --> CoinvariantModel
  CyclicCommutantSpanning["CyclicCommutantSpanning"]
  RowColumnSeparatingCertificate["RowColumnSeparatingCertificate"]
  CoinvariantModel --> RowColumnSeparatingCertificate
  CyclicCommutantSpanning --> RowColumnSeparatingCertificate
  TableauRowColumnStabilizers --> RowColumnSeparatingCertificate
  DominanceOnPartitions --> RowColumnSeparatingCertificate
  DegenerateAffineHeckeAlgebra --> RowColumnSeparatingCertificate
  FailureForSeminormalIdempotents["FailureForSeminormalIdempotents"]
  SeminormalSeparatingCertificate --> FailureForSeminormalIdempotents
  DegenerateAffineHeckeAlgebra --> FailureForSeminormalIdempotents
  DominanceOnPartitions --> FailureForSeminormalIdempotents
  SeminormalTableauProjector --> FailureForSeminormalIdempotents
  CoinvariantModel --> FailureForSeminormalIdempotents
  SeminormalSeparatingCertificate["SeminormalSeparatingCertificate"]
  CoinvariantModel --> SeminormalSeparatingCertificate
  CyclicCommutantSpanning --> SeminormalSeparatingCertificate
  SeminormalTableauProjector --> SeminormalSeparatingCertificate
  FailureOfSymmetricIdealReduction["FailureOfSymmetricIdealReduction"]
  DegenerateAffineHeckePBW --> FailureOfSymmetricIdealReduction
  TableauRowColumnStabilizers --> FailureOfSymmetricIdealReduction
  DominanceOnPartitions --> FailureOfSymmetricIdealReduction
  ThreeStrandExamplesVanish["ThreeStrandExamplesVanish"]
  DegenerateAffineHeckePBW --> ThreeStrandExamplesVanish
  PolynomialCollapseOverTheCentre["PolynomialCollapseOverTheCentre"]
  DegenerateAffineHeckePBW --> PolynomialCollapseOverTheCentre
  SymmetricGroupCoxeterPresentation["SymmetricGroupCoxeterPresentation"]
  DegenerateAffineHeckeAlgebra["DegenerateAffineHeckeAlgebra"]
  SymmetricGroupCoxeterPresentation --> DegenerateAffineHeckeAlgebra
  StandardYoungTableau["StandardYoungTableau"]
  DominanceOnPartitions["DominanceOnPartitions"]
  TableauRowColumnStabilizers["TableauRowColumnStabilizers"]
  StandardYoungTableau --> TableauRowColumnStabilizers
  SeminormalTableauProjector["SeminormalTableauProjector"]
  StandardYoungTableau --> SeminormalTableauProjector
  DegenerateAffineHeckePBW["DegenerateAffineHeckePBW"]
  DegenerateAffineHeckeAlgebra --> DegenerateAffineHeckePBW
  SymmetricGroupCoxeterPresentation --> DegenerateAffineHeckePBW
```
