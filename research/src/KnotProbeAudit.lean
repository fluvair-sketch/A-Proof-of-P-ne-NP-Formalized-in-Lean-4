import KnotReaderAudit
import KnotCollision

/-! Incremental audit above KnotReaderAudit. All three extensions and their
transitive dependencies are checked against the same axiom rule. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for name in [`p_ne_np,`PNP.OpenProblems.strict_joint_replay] do
    if (env.find? name).isSome then throwError "Unexpected admitted layer {name}"
  let modules : List Name := [`KnotScan, `KnotFoxProbe, `KnotCollision]
  let allowed := [``propext,``Classical.choice,``Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for (n,info) in env.constants.toList do
    let some k := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[k.toNat]!
    unless modules.contains m do continue
    seen := seen.insert m
    if let .axiomInfo _ := info then throwError "Local axiom {n}"
    if info.type.hasSorry || (info.value? true).any (fun v => v.hasSorry) then
      throwError "Admitted declaration {n}"
    if let .thmInfo _ := info then
      count := count+1
      for ax in (← Lean.collectAxioms n) do
        unless allowed.contains ax do throwError "Unapproved dependency {ax} in {n}"
  for m in modules do
    unless seen.contains m do throwError "Unloaded module {m}"
  logInfo m!"PASS {modules.length} additional modules, {count} theorem declarations including generated and private, standard axioms only. Main gap not imported."
open KnotRoundTrip
#check Scan.counts
#check Scan.raw_parity
#check FoxProbe.observe
#check FoxProbe.expires
#check Collision.inherited
#check Collision.final
#print axioms Scan.genuine
#print axioms FoxProbe.expires
#print axioms Collision.final
