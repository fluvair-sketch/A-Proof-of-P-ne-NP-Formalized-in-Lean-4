import KnotSynthesis
import Lean

/-! Audit the checked branch, separate from the strict original gate. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for name in [`p_ne_np,`PNP.OpenProblems.strict_joint_replay] do
    if (env.find? name).isSome then throwError "Unexpected admitted layer {name}"
  let modules : List Name := [`KnotBraid, `KnotFlux, `KnotFiber, `KnotShear, `KnotGenus, `KnotRoute, `KnotLink, `KnotBoundary, `KnotTime, `KnotClock, `KnotPivots, `KnotFamily, `KnotCost, `KnotEndpoint, `KnotControl, `KnotOrbit, `KnotThree, `KnotNine, `KnotPrefix, `KnotColour, `KnotSynthesis]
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
  logInfo m!"PASS {modules.length} modules, {count} theorem declarations including generated and private, standard axioms only. Main gap not imported."
  logInfo "No unconditional P versus NP result is claimed."
open KnotRoundTrip
#check Flux.complete
#check Fiber.actual
#check Route.two_prices
#check Surface.failure_rank
#check Three.single
#check Nine.hidden
#check Pivots.linking
#check Obstruction.deterministic
#check Time.batch
#check Time.finite_observer
#check Synthesis.control
#check Endpoint.under_collapse
#check Synthesis.compensate
#check Cost.original
#check Menu.together
#check Synthesis.joint_result
#print axioms Synthesis.joint_result
#print axioms Synthesis.compensate
#print axioms Endpoint.under_collapse
#print axioms Three.single
#print axioms Nine.hidden
#print axioms Time.physical
