import PNPBlueprint.SingleClockNativeOneCodeChecker

/-! Executable raw checker: the native machine is decoded from the
actual input prefix, not a noncomputable descOfTM call. The separately
charged zero-junk initial state and unary width are still input
fields. This is computable Lean code plus exact agreement, not an
FP bound in the original Turing-machine model. -/
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

def rawOneCodeCore (k : Nat) (raw : TMDesc) (desc junk row : List Bool)
    (w d stateNo : Nat) (code : RawCircuit) : Bool :=
  match decodeTrialBits (k:=k) w (nativeTrialDecodeState raw) row with
  | none => true
  | some (.initial _) =>
    if distinctB (initialAddr (k:=k) w row) then
      (code.eval? (checkpointInitialPayload w k stateNo desc junk row)).getD false
    else true
  | some (.closure t m _ _) => closureGuardedRawCircuit (k:=k) raw (desc++junk) row w d t m code
  | some (.forbid t m _ _) => forbidRawArm (k:=k) raw w d t row m code

/-- A charged unary width carrier and the whole original input are explicit.
The canonical prefix comparison avoids treating an arbitrary decoder
fallback descriptor as a valid description of the original word.
The phase start state is a supplied numeral, not qstart. -/
def parsedOneCodeChecker (k : Nat) (x row paidWidth : List Bool)
    (d stateNo : Nat) (code : RawCircuit) : Option Bool :=
  let raw := decodeDesc x
  let desc := encodeDesc raw
  if x.take desc.length = desc ∧ stateNo < 2^raw.w+1 then
    some (rawOneCodeCore k raw desc (x.drop desc.length) row paidWidth.length d stateNo code)
  else none

theorem rawOneCodeCore_on_native {j : Nat} (k : Nat) (D : TM j)
    (junk row : List Bool) (B d : Nat) (code : RawCircuit) :
    let raw := (nativePackedCompilerTM D).descOfTM
    rawOneCodeCore k raw (encodeDesc raw) junk row (nativeTrialWidth raw B d) d
      (rawCompilerCheckpoint D []).state.val code =
      nativeOneCodeChecker k D junk row B d code := rfl

theorem parsedOneCodeChecker_original {j : Nat} (k : Nat) (D : TM j)
    (junk row paidWidth : List Bool) (B d : Nat) (code : RawCircuit)
    (pay : paidWidth.length = nativeTrialWidth (nativePackedCompilerTM D).descOfTM B d) :
    let raw := (nativePackedCompilerTM D).descOfTM
    let w := nativeTrialWidth raw B d
    parsedOneCodeChecker k (encodeDesc raw ++ junk) row paidWidth d
      (rawCompilerCheckpoint D []).state.val code =
      some (testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w (nativeTrialDecodeState raw)
        (invariantOfCode (k:=k) raw w code) row) := by
  dsimp only
  let M := nativePackedCompilerTM D
  let raw := M.descOfTM
  let desc := encodeDesc raw
  have hdecode : decodeDesc (desc++junk) = raw :=
    decodeDesc_encodeDesc_append (TM.descOfTM_wf M) junk
  have hq : (rawCompilerCheckpoint D []).state.val < 2^raw.w+1 :=
    (show Fin (2^raw.w+1) from (rawCompilerCheckpoint D []).state).isLt
  change parsedOneCodeChecker k (desc++junk) row paidWidth d
    (rawCompilerCheckpoint D []).state.val code = _
  unfold parsedOneCodeChecker
  dsimp only
  rw [hdecode]
  rw [List.take_left,List.drop_left,if_pos ⟨rfl,hq⟩,pay]
  exact congrArg some ((rawOneCodeCore_on_native k D junk row B d code).trans
    (nativeOneCodeChecker_exact k D junk row B d code))

#print axioms rawOneCodeCore_on_native
#print axioms parsedOneCodeChecker_original
end PNPBlueprint.FixedAlternation.NativeSafety