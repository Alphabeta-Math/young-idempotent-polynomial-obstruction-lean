import Lean
import Proofs.FailureOfSymmetricIdealReduction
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
  let id := `FailureOfSymmetricIdealReduction
  let eq := `HeckePBW.family.eq_1
  logInfo m!"{id}: {eq} comes from {origin env eq}"
  let some d := env.find? eq | throwError "Missing equation"
  logInfo m!"{d.type}"
  let (_, t) := (closureWithin env (origin env id) ((env.find? id).get!.value? true).get!.getUsedConstants).run ({},{})
  for n in t.2 do
    if (origin env n).toString.startsWith "Proofs.ThreeStrandExamplesVanish" then
      logInfo m!"Unexpected sibling {n}"
