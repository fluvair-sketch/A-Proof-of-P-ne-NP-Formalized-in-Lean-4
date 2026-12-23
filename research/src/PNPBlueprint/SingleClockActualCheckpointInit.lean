import PNPBlueprint.SingleClockFiniteRowEnumeration
import Complexitylib.Circuits.Encoding.Defs

/-! Native INIT for the original nonempty compiler checkpoint, not the
fresh TM start. The two writable word sources and all heads are the
actual checkpoint, and the state is its genuine raw Fin code.
This is an exact semantic payload producer, not an FP proof. -/

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

def checkpointWritable {k : Nat} (desc junk : List Bool)
    (a : Fin k → Writable) (i : Fin k) : Γ :=
  let len := (desc++junk).length
  match a i with
  | .work p => (Tape.init (len.bits.map Γ.ofBool)).cells p
  | .out p => (Tape.init ((pair desc len.bits).map Γ.ofBool)).cells p

/-- Reads preexisting work and output of the actual prep checkpoint. In
particular positive work/output cells are not defaulted to blank. -/
theorem checkpointWritable_exact {j k : Nat} (D : TM j) (junk : List Bool)
    (a : Fin k → Writable) (i : Fin k) :
    let M := nativePackedCompilerTM D
    checkpointWritable (encodeDesc M.descOfTM) junk a i =
      viewCell (rawCompilerCheckpoint D junk) (a i) := by
  dsimp only
  cases hh : a i <;> simp only [checkpointWritable,hh,viewCell] <;> rfl

def initialAddr (width : Nat) (row : List Bool) {k : Nat} (i : Fin k) : Writable :=
  let q := 2+5*width + i.val*(width+1)
  let a := readNatField row (q+1) width
  if row[q]?.getD false then .out a else .work a

/-- Exactly the original tagged decoder's address map on an INIT result:
time, old value and writable heads in the raw trial are not trusted. -/
theorem decoded_initial_addr {k w : Nat} {Q : Type}
    (state : Nat → Option Q) (row : List Bool) (a : Fin k → Writable)
    (hr : decodeTrialBits w state row = some (.initial a)) :
    a = initialAddr w row := by
  unfold decodeTrialBits at hr
  split at hr
  · simp at hr
  · dsimp only at hr
    split at hr
    all_goals try simp at hr
    all_goals
      first
      | exact hr.symm
      | cases hs : state (readNatField row (2+w) w) <;>
          simp [hs,Option.bind] at hr

def initialValueBits : Γ → List Bool
  | .zero => [false,false]
  | .one => [false,true]
  | .blank => [true,false]
  | .start => [true,true]

def checkpointInitialPayload (w k stateId : Nat)
    (desc junk row : List Bool) : List Bool :=
  let bits := (desc++junk).length.bits
  let a : Fin k → Writable := initialAddr w row
  Nat.toBits w 0 ++ Nat.toBits w stateId ++ Nat.toBits w (desc.length+1) ++
    Nat.toBits w (bits.length+1) ++ Nat.toBits w ((pair desc bits).length+1) ++
    ((row.drop (2+5*w)).take (k*(w+1))) ++
    (List.ofFn fun i : Fin k => initialValueBits (checkpointWritable desc junk a i)).flatten

/-- Exact output of the real INIT consumer on an actual decoded row, with
the original retained circuit. The realization of the Boolean invariant
on this concrete literal packet is an explicit premise. -/
theorem actual_checkpoint_init {j k : Nat} (D : TM j) (junk row : List Bool)
    (B deadline : Nat) (c : RawCircuit) (bit : Bool)
    (A : BoolInv k (nativePackedCompilerTM D).descOfTM.toTM.Q)
    (a : Fin k → Writable)
    (hr : decodeTrialBits
        (nativeTrialWidth (nativePackedCompilerTM D).descOfTM B deadline)
        (nativeTrialDecodeState (nativePackedCompilerTM D).descOfTM) row = some (.initial a))
    (run : let M := nativePackedCompilerTM D
           c.eval? (checkpointInitialPayload (nativeTrialWidth M.descOfTM B deadline) k
             (rawCompilerCheckpoint D []).state.val (encodeDesc M.descOfTM) junk row) = some bit)
    (realizes : let c0 := rawCompilerCheckpoint D junk
      bit = A 0 (viewMeta c0) (initialAddr
        (nativeTrialWidth (nativePackedCompilerTM D).descOfTM B deadline) row)
        (fun i => checkpointWritable (encodeDesc (nativePackedCompilerTM D).descOfTM)
          junk (initialAddr (nativeTrialWidth (nativePackedCompilerTM D).descOfTM B deadline) row) i)) :
    let M := nativePackedCompilerTM D
    let d := M.descOfTM
    testTrialBits d.toTM (rawCompilerCheckpoint D junk) deadline
      (nativeTrialWidth d B deadline) (nativeTrialDecodeState d) A row =
      if distinctB (initialAddr (k:=k) (nativeTrialWidth d B deadline) row) then
        (c.eval? (checkpointInitialPayload (nativeTrialWidth d B deadline) k
          (rawCompilerCheckpoint D []).state.val (encodeDesc d) junk row)).getD false
      else true := by
  dsimp only
  have hb := run
  dsimp only at hb
  rw [hb,Option.getD_some]
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ hr]
  have he := decoded_initial_addr _ row a hr
  rw [he]
  simp only [testTrial]
  congr 1
  rw [realizes]
  congr 1

/-- The state header is not invented from the descriptor's qstart:
the fixed zero-pad probe's raw state is exactly the original checkpoint
state on any junk, and all three charged head sizes match the payload. -/
theorem checkpointInitialMeta_exact {j : Nat} (D : TM j) (junk : List Bool) :
    let M := nativePackedCompilerTM D
    let desc := encodeDesc M.descOfTM
    let c := rawCompilerCheckpoint D junk
    let m0 := viewMeta c
    (m0.state.val,m0.inputHead,m0.workHead,m0.outHead) =
      ((rawCompilerCheckpoint D []).state.val,desc.length+1,
        (desc++junk).length.bits.length+1,
        (pair desc (desc++junk).length.bits).length+1) := by
  dsimp only
  rw [show (viewMeta (rawCompilerCheckpoint D junk)).state =
      (rawCompilerCheckpoint D []).state from rawCompiler_checkpoint_state D junk]
  rfl

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.actual_checkpoint_init
