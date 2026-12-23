import PNPBlueprint.SingleClockActualUniformCompactLanguage
import PNPBlueprint.SingleClockCompactQuadraticTransfer
import PNPBlueprint.SingleClockUniformCompactNativeFaithfulness

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

noncomputable def actualCompactQ (k : Nat) (budget : Polynomial Nat) : Language :=
  uniformCompactLanguage actualMeteredPhaseWord k budget

def ActualPostPrepReject {j : Nat} (D : TM j) (k pad : Nat) : Prop :=
  let raw := fixedNativeDesc D
  let desc := encodeDesc raw
  let junk := List.replicate pad false
  ∃ (T : Nat) (f : Cfg 1 raw.toTM.Q),
    T ≤ 2^uniformShortClockExp k desc (desc++junk).length.bits ∧
    raw.toTM.reachesIn T (rawCompilerCheckpoint D junk) f ∧
    raw.toTM.halted f ∧ f.output.cells 1 ≠ Γ.one

def ShortActualIndexedReader {j : Nat} (D : TM j) (k pad : Nat) (budget : Polynomial Nat) : Prop :=
  let raw := fixedNativeDesc D
  let desc := encodeDesc raw
  let junk := List.replicate pad false
  let packet := selfPacket (nativePackedCompilerTM D) pad
  let w := uniformShortClockWidth raw.w k desc (desc++junk).length.bits
  ∃ C : RawCircuit, C.encode.length ≤ budget.eval packet.length ∧
    ∀ t m a v, NativeFits w t m a →
      (invariantOfCode (k:=k) raw w C t m a v = true ↔
        ActualTraceInv raw.toTM (rawCompilerCheckpoint D junk) t m a v)

/-- The structural leaf is purely existential after fixing the output
language and budget. Only actual, late rejecting compiled-image executions
need witnesses. No circuit family constructor and no accepting-side supply. -/
def actualCofinalRejectingSupply (k : Nat) (budget : Polynomial Nat) : Prop :=
  ∀ (j a : Nat) (D : TM j) (U : Nat → Nat),
    D.DecidesInTime (actualCompactQ k budget) U → U =O (· ^ a) →
    ∀ cut, (∀ pad ≥ cut, ActualPostPrepReject D k pad) →
      ∃ pad ≥ cut, ShortActualIndexedReader D k pad budget

/-- Exact cofinal reduction on the compiler image. Its open supply leaf
must hold for one fixed arity and budget, chosen before Q and D.  A
collapse lemma for this bounded alternation provides the explicit
`hPacket` argument independently. -/
theorem actualCompact_diagonal_of_cofinalSupply (k : Nat) (hk : 0 < k)
    (budget : Polynomial Nat)
    (hPacket : P = NP → actualCompactQ k budget ∈ P)
    (hSupply : actualCofinalRejectingSupply k budget) : P ≠ NP := by
  intro hEq
  let Q := actualCompactQ k budget
  have hP : Q ∈ P := hPacket hEq
  obtain ⟨a,j,D,U,hD,hU⟩ := Set.mem_iUnion.mp hP
  obtain ⟨hsmall,cut,hRun⟩ := native_ownMutableCompiler_certificate D U hD hU
  obtain ⟨hfit,hphase⟩ := actualPhaseCanonical_checks D
  have hReject (pad : Nat) (hpad : cut ≤ pad) : ActualPostPrepReject D k pad := by
    obtain ⟨T,ht,c,hr,hh,hbit⟩ := nativeQuadraticPacket_rawReplay D k pad (hRun pad hpad)
    have hno : c.output.cells 1 ≠ Γ.one := by
      intro hy
      exact (uniformCompactLanguage_sound D k pad T actualMeteredPhaseWord budget hfit hphase
        hk c hr hh hy ht) (hbit.mpr hy)
    exact ⟨T,c,ht,hr,hh,hno⟩
  obtain ⟨pad,hpad,hReader⟩ := hSupply j a D U hD hU cut hReject
  obtain ⟨T,c,ht,hr,hh,hn⟩ := hReject pad hpad
  have hyes := uniformCompactLanguage_complete_of_indexed_trace D k pad T actualMeteredPhaseWord
    budget hfit hphase hk c hr hh hn hReader
  obtain ⟨T',ht',f',hr',hh',hbit'⟩ := nativeQuadraticPacket_rawReplay D k pad (hRun pad hpad)
  exact (uniformCompactLanguage_sound D k pad T' actualMeteredPhaseWord budget hfit hphase
    hk f' hr' hh' (hbit'.mp hyes) ht') hyes

end PNPBlueprint.FixedAlternation.NativeSafety
