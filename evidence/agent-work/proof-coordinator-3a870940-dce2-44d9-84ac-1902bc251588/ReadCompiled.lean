import Lean
import Proofs.CyclicCommutantSpanning
import Proofs.StandardYoungTableau
import Proofs.DominanceOnPartitions
import Proofs.TableauRowColumnStabilizers
import Proofs.SeminormalTableauProjector
import Proofs.SymmetricGroupCoxeterPresentation
import Proofs.DegenerateAffineHeckeAlgebra
import Proofs.DegenerateAffineHeckePBW
import Proofs.CoinvariantModel
import Proofs.ParabolicSandwichFactorization
import Proofs.ThreeStrandExamplesVanish
import Proofs.FailureOfSymmetricIdealReduction
import Proofs.RowColumnSeparatingCertificate
import Proofs.ParabolicSandwichDegreeGap
import Proofs.FailureForNormalizedRowColumnIdempotents
import Proofs.SeminormalSeparatingCertificate
import Proofs.PolynomialCollapseOverTheCentre
import Proofs.EvaluatedRegularModuleNoncollapse
import Proofs.RowColumnTripleProductDegree
import Proofs.FailureForSeminormalIdempotents

open Lean
set_option maxHeartbeats 0

def origin (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)).getD Name.anonymous

partial def closureWithin (env : Environment) (home : Name) (seeds : Array Name) :
    StateM (NameSet × NameSet) Unit := do
  for n in seeds do
    if origin env n != home then
      modify fun s => (s.1, s.2.insert n)
    else if !(← get).1.contains n then
      modify fun s => (s.1.insert n, s.2)
      if let some d := env.find? n then
        closureWithin env home d.type.getUsedConstants
        if let some v := d.value? true then
          closureWithin env home v.getUsedConstants
run_cmd do
  let env ← getEnv
  let mut output := ""
  for root in #[`CyclicCommutantSpanning, `StandardYoungTableau, `DominanceOnPartitions, `TableauRowColumnStabilizers, `SeminormalTableauProjector, `SymmetricGroupCoxeterPresentation, `DegenerateAffineHeckeAlgebra, `DegenerateAffineHeckePBW, `CoinvariantModel, `ParabolicSandwichFactorization, `ThreeStrandExamplesVanish, `FailureOfSymmetricIdealReduction, `RowColumnSeparatingCertificate, `ParabolicSandwichDegreeGap, `FailureForNormalizedRowColumnIdempotents, `SeminormalSeparatingCertificate, `PolynomialCollapseOverTheCentre, `EvaluatedRegularModuleNoncollapse, `RowColumnTripleProductDegree, `FailureForSeminormalIdempotents] do
    let some d := env.find? root | throwError "missing {root}"
    let some v := d.value? true | throwError "no proof value {root}"
    let home := origin env root
    let (_, typeSets) := (closureWithin env home d.type.getUsedConstants).run ({}, {})
    let (_, valSets) := (closureWithin env home v.getUsedConstants).run ({}, {})
    output := output ++ s!"ROOT|{root}|{home}\n"
    for (tag, s) in [("T",typeSets.2),("V",valSets.2),("L", valSets.1)] do
      for n in s do
        let range ← findDeclarationRanges? n
        let line := (range.map (·.selectionRange.pos.line)).getD 0
        output := output ++ s!"{tag}|{origin env n}|{n}|{line}\n"
  IO.FS.writeFile "compiled-deps.tsv" output
