import Lean
import PNP.Checked
import WeavingCore
import WeavingJointRank
/-! Fail the build if the local checked closure imports the open answer,
    contains an admission or axiom, or has a theorem with a nonstandard
    transitive axiom. Pure import modules are checked for presence too. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for n in [`p_ne_np, `PNP.OpenProblems.strict_joint_replay] do
    if (env.find? n).isSome then throwError "Unexpected target declaration {n}"
  let modules := ("PNP.Analytic PNP.ArithmeticTransfer PNP.Checked PNP.ClockBridge PNP.Determinant PNP.EqualityExtension PNP.FiniteExclusion PNP.KernelTensor PNP.MarkedSweep PNP.MixedDirections PNP.Observation PNP.PrefixLanguage PNP.Projection PNP.Prune PNP.Replay PNP.SATSelection PNP.SpikeGeneration PNP.SweepBase PNP.SweepJob PNP.SweepLower PNP.SweepProgram PNP.SweepTime PNP.SweepTrack PNP.Transfer PNP.TriangleSimulation PNP.Upstream PNP.Weaving PNP.WeightedDet Weave.AffineWall Weave.Anchored Weave.Cauchy Weave.DegreeSix Weave.KernelConstants Weave.OddCube Weave.SharedFaces Weave.Sharp Weave.Verified WeavingAttainment WeavingColumn WeavingCore WeavingJointRank WeavingLattice WeavingOrder WeavingSharp WeavingSpectrum WeavingWidth".splitOn " ").map String.toName
  let scope : NameSet := modules.foldl (fun a m => a.insert m) {}
  let loaded : NameSet := env.header.moduleNames.foldl (fun a m => a.insert m) {}
  for m in modules do
    unless loaded.contains m do throwError "Missing import {m}"
  for m in [`PNP.OpenProblems, `PNP.Main, `FinalGate] do
    if loaded.contains m then throwError "Open layer imported: {m}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut proofs : Nat := 0
  let mut declarations : Nat := 0
  let mut used : NameSet := {}
  for (n,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless scope.contains mod do continue
    declarations := declarations + 1
    if let .axiomInfo _ := info then throwError "Local axiom {n}"
    if info.type.hasSorry || (info.value? true).any (fun v => v.hasSorry) then
      throwError "Admitted declaration {n}"
    if let .thmInfo _ := info then
      proofs := proofs + 1
      for ax in (← Lean.collectAxioms n) do
        unless allowed.contains ax do throwError "Unapproved dependency {ax} in {n}"
        used := used.insert ax
  if proofs == 0 then throwError "No theorems in checked scope"
  logInfo m!"PASS AuditCore {modules.length} source modules, {declarations} declarations, {proofs} theorem declarations including private and generated declarations."
  logInfo m!"Axioms used by local theorems: {used.toList}"
  logInfo "No unconditional separation is asserted."
