import PNPBlueprint.SingleClockUniformCompactAlternation
import PNPBlueprint.SingleClockHaltCappedSupply

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

theorem uniformCanonicalWorker_testTrial {j : Nat} (D : TM j) (k pad : Nat)
    (phaseReader : List Bool → List Bool) (c : RawCircuit) (row : List Bool)
    (hfit : (phaseReader (encodeDesc (fixedNativeDesc D))).length ≤ (fixedNativeDesc D).w+1)
    (hphase : Nat.fromBits (phaseReader (encodeDesc (fixedNativeDesc D))) =
      (rawCompilerCheckpoint D []).state.val) :
    let raw := fixedNativeDesc D
    let junk := List.replicate pad false
    let desc := encodeDesc raw
    let total := (desc++junk).length.bits
    let w := uniformShortClockWidth raw.w k desc total
    let d := 2^(uniformShortClockExp k desc total)
    uniformCompactWorker phaseReader k (pair (pair (selfPacket (nativePackedCompilerTM D) pad) c.encode) row) =
      [testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w (nativeTrialDecodeState raw)
        (invariantOfCode (k:=k) raw w c) row] := by
  dsimp only
  let raw := fixedNativeDesc D
  let junk := List.replicate pad false
  let desc := encodeDesc raw
  let total := (desc++junk).length.bits
  let w := uniformShortClockWidth raw.w k desc total
  let d := 2^(uniformShortClockExp k desc total)
  let B := compactPacketRadius k desc total
  let P := fun w => rawOneCodeCore k raw desc junk row w d (rawCompilerCheckpoint D []).state.val c =
    testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w (nativeTrialDecodeState raw)
      (invariantOfCode (k:=k) raw w c) row
  have hp : P (nativeTrialWidth raw B d) :=
    (rawOneCodeCore_on_native k D junk row B d c).trans
      (nativeOneCodeChecker_exact k D junk row B d c)
  have he : w = nativeTrialWidth raw B d := uniformShortWidth_original raw k desc total
  have hP : P w := (congrArg P he).mpr hp
  exact (uniformCompactWorker_canonical_exact D k pad phaseReader c row hfit hphase).trans
    (congrArg (fun b : Bool => [b]) hP)

theorem uniformCanonicalWorker_row_length {j : Nat} (D : TM j) (k pad : Nat) :
    let raw := fixedNativeDesc D
    let desc := encodeDesc raw
    let total := (desc ++ List.replicate pad false).length.bits
    uniformCompactRowLength k (selfPacket (nativePackedCompilerTM D) pad) =
      trialBitLength k (uniformShortClockWidth raw.w k desc total) := by
  dsimp only
  unfold uniformCompactRowLength selfPacket selfPadded selfDesc
  simp only [pairFst_pair,pairSnd_pair]
  have H := rawStepPrefixWidth_exact (fixedNativeDesc D) []
  rw [List.append_nil] at H
  exact congrArg (fun u => trialBitLength k (uniformShortClockWidth u k (encodeDesc (fixedNativeDesc D))
    (encodeDesc (fixedNativeDesc D)++List.replicate pad false).length.bits)) H

/-- No postulated normalization of guessed code bytes: a real distinct
INIT accepted on a physical row implies the same guessed code is genuine. -/
theorem uniformCanonicalPassing_extract_code {j : Nat} (D : TM j) (k pad : Nat)
    (phaseReader : List Bool → List Bool) (code : List Bool)
    (h : ∀ row, row.length = uniformCompactRowLength k (selfPacket (nativePackedCompilerTM D) pad) →
      uniformCompactWorker phaseReader k (pair (pair (selfPacket (nativePackedCompilerTM D) pad) code) row) = [true]) :
    ∃ C : RawCircuit, code = C.encode := by
  classical
  let raw := fixedNativeDesc D
  let junk := List.replicate pad false
  let desc := encodeDesc raw
  let total := (desc++junk).length.bits
  let w := uniformShortClockWidth raw.w k desc total
  let d := 2^(uniformShortClockExp k desc total)
  let B := compactPacketRadius k desc total
  let a : Fin k → Writable := fun i => .work i.val
  have htrial : trialAtMost B d (.initial a : Trial k raw.toTM.Q) := by
    intro i
    change i.val ≤ B+d
    exact ((Nat.le_of_lt i.isLt).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
  obtain ⟨row,hlen,hdec⟩ := nativeTrialCodecCovers raw B d (.initial a) htrial
  have hw : w = nativeTrialWidth raw B d := uniformShortWidth_original raw k desc total
  rw [← hw] at hlen hdec
  have hpass := h row (hlen.trans (uniformCanonicalWorker_row_length D k pad).symm)
  have hinit := (rawInitTagOK_exact raw w k row).mpr ⟨a,hdec⟩
  unfold uniformCompactWorker selfPacket selfPadded selfDesc at hpass
  simp only [pairFst_pair,pairSnd_pair] at hpass
  have hwidth : rawStepPrefixWidth desc = raw.w := by
    have H := rawStepPrefixWidth_exact raw []
    rw [List.append_nil] at H
    exact H
  change virtualTrialDispatcher (uniformShortClockWidth (rawStepPrefixWidth desc) k desc total)
    k (rawStepPrefixWidth desc) code (phaseReader desc)
      (uniformShortDeadlineBits (rawStepPrefixWidth desc) k desc total) desc total row = [true] at hpass
  rw [hwidth] at hpass
  unfold virtualTrialDispatcher at hpass
  have hP : virtualInitArm w k code (phaseReader desc) desc total row = [true] := by
    rw [if_pos hinit] at hpass
    exact hpass
  unfold virtualInitArm at hP
  have ha := decoded_initial_addr _ row a hdec
  have hdist : distinctB (initialAddr (k:=k) w row) = true := by
    rw [← ha,distinctB_correct]
    intro i j e
    exact Fin.ext (Writable.work.inj e)
  rw [if_pos ((initGuard_exact w code row hlen).mpr hdist)] at hP
  let x := pair code (virtualInitPayload w k (phaseReader desc) desc total row)
  have hbit : (strictCircuitResult x).head?.getD false = true :=
    (List.cons.inj hP).1
  have hxlen : (strictCircuitResult x).length ≤ 1 := by
    unfold strictCircuitResult checkedCircuitInnerResult
    split
    · split <;> simp
    · simp
  cases H : strictCircuitResult x with
  | nil => simp [H] at hbit
  | cons b bs =>
    have hbs : bs = [] := by
      rw [H] at hxlen
      apply List.length_eq_zero_iff.mp
      exact Nat.le_zero.mp (Nat.le_of_succ_le_succ hxlen)
    rw [hbs] at H
    obtain ⟨C,x',hX,_⟩ := strictCircuitResult_sound _ _ H
    exact ⟨C,by simpa only [x,pairFst_pair] using congrArg pairFst hX⟩

theorem uniformCompactLanguage_faithful {j : Nat} (D : TM j) (k pad : Nat)
    (phaseReader : List Bool → List Bool) (budget : Polynomial Nat)
    (hfit : (phaseReader (encodeDesc (fixedNativeDesc D))).length ≤ (fixedNativeDesc D).w+1)
    (hphase : Nat.fromBits (phaseReader (encodeDesc (fixedNativeDesc D))) =
      (rawCompilerCheckpoint D []).state.val) :
    let raw := fixedNativeDesc D
    let junk := List.replicate pad false
    let desc := encodeDesc raw
    let total := (desc++junk).length.bits
    let packet := selfPacket (nativePackedCompilerTM D) pad
    let w := uniformShortClockWidth raw.w k desc total
    let d := 2^(uniformShortClockExp k desc total)
    packet ∈ uniformCompactLanguage phaseReader k budget ↔
      ∃ C : RawCircuit, C.encode.length ≤ budget.eval packet.length ∧
        ∀ row, row.length = trialBitLength k w →
          testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w (nativeTrialDecodeState raw)
            (invariantOfCode (k:=k) raw w C) row = true := by
  dsimp only
  let packet := selfPacket (nativePackedCompilerTM D) pad
  let raw := fixedNativeDesc D
  let desc := encodeDesc raw
  let junk := List.replicate pad false
  let total := (desc++junk).length.bits
  let w := uniformShortClockWidth raw.w k desc total
  have hL : uniformCompactRowLength k packet = trialBitLength k w := uniformCanonicalWorker_row_length D k pad
  change (uniformCompactDomain packet ∧ ∃ code, code.length ≤ budget.eval packet.length ∧
    ∀ row, row.length = uniformCompactRowLength k packet →
      uniformCompactWorker phaseReader k (pair (pair packet code) row) = [true]) ↔ _
  constructor
  · rintro ⟨_,code,hc,hall⟩
    obtain ⟨C,rfl⟩ := uniformCanonicalPassing_extract_code D k pad phaseReader code hall
    refine ⟨C,hc,fun row hrow => ?_⟩
    have H := uniformCanonicalWorker_testTrial D k pad phaseReader C row hfit hphase
    dsimp only at H
    change uniformCompactWorker phaseReader k (pair (pair packet C.encode) row) = _ at H
    rw [hall row (hrow.trans hL.symm)] at H
    exact (List.cons.inj H).1.symm
  · rintro ⟨C,hc,hall⟩
    refine ⟨uniformCompactDomain_own D pad,C.encode,hc,fun row hrow => ?_⟩
    have H := uniformCanonicalWorker_testTrial D k pad phaseReader C row hfit hphase
    dsimp only at H
    exact H.trans (congrArg (fun b : Bool => [b]) (hall row (hrow.trans hL)))

/-- True accepting actual canonical replay precludes any compact certificate
at the chosen uniform deadline; code existence for rejecting paths is not
assumed. -/
theorem uniformCompactLanguage_sound {j : Nat} (D : TM j) (k pad T : Nat)
    (phaseReader : List Bool → List Bool) (budget : Polynomial Nat)
    (hfit : (phaseReader (encodeDesc (fixedNativeDesc D))).length ≤ (fixedNativeDesc D).w+1)
    (hphase : Nat.fromBits (phaseReader (encodeDesc (fixedNativeDesc D))) =
      (rawCompilerCheckpoint D []).state.val)
    (hk : 0 < k) (f : Cfg 1 (fixedNativeDesc D).toTM.Q)
    (hr : (fixedNativeDesc D).toTM.reachesIn T (rawCompilerCheckpoint D (List.replicate pad false)) f)
    (hh : (fixedNativeDesc D).toTM.halted f) (hyes : f.output.cells 1 = Γ.one)
    (ht : T ≤ 2^(uniformShortClockExp k (encodeDesc (fixedNativeDesc D))
      (encodeDesc (fixedNativeDesc D)++List.replicate pad false).length.bits)) :
    selfPacket (nativePackedCompilerTM D) pad ∉ uniformCompactLanguage phaseReader k budget := by
  intro hIn
  obtain ⟨C,_,hC⟩ := (uniformCompactLanguage_faithful D k pad phaseReader budget hfit hphase).mp hIn
  let raw := fixedNativeDesc D
  let desc := encodeDesc raw
  let junk := List.replicate pad false
  let total := (desc++junk).length.bits
  let d := 2^(uniformShortClockExp k desc total)
  let B := compactPacketRadius k desc total
  let w := uniformShortClockWidth raw.w k desc total
  have hB : k ≤ B+d := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hm : metaAtMost B (viewMeta (rawCompilerCheckpoint D junk)) := fixedNativeRadius_heads D k junk
  have H : w = nativeTrialWidth raw B d := uniformShortWidth_original raw k desc total
  have hreads : ∀ row : List Bool, row.length = trialBitLength k w →
      testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w (nativeTrialDecodeState raw)
        (invariantOfCode (k:=k) raw w C) row = true := hC
  rw [H] at hreads
  exact (nativeBoundedRawTrial_rejects raw (rawCompilerCheckpoint D junk) f B d T
    (invariantOfCode (k:=k) raw (nativeTrialWidth raw B d) C) hk hB hm hr ht hh hreads) hyes

theorem uniformCompactLanguage_complete_of_indexed_trace {j : Nat} (D : TM j) (k pad T : Nat)
    (phaseReader : List Bool → List Bool) (budget : Polynomial Nat)
    (hfit : (phaseReader (encodeDesc (fixedNativeDesc D))).length ≤ (fixedNativeDesc D).w+1)
    (hphase : Nat.fromBits (phaseReader (encodeDesc (fixedNativeDesc D))) =
      (rawCompilerCheckpoint D []).state.val)
    (hk : 0 < k) (f : Cfg 1 (fixedNativeDesc D).toTM.Q)
    (hr : (fixedNativeDesc D).toTM.reachesIn T (rawCompilerCheckpoint D (List.replicate pad false)) f)
    (hh : (fixedNativeDesc D).toTM.halted f) (hn : f.output.cells 1 ≠ Γ.one) :
    let raw := fixedNativeDesc D
    let desc := encodeDesc raw
    let junk := List.replicate pad false
    let total := (desc++junk).length.bits
    let w := uniformShortClockWidth raw.w k desc total
    let packet := selfPacket (nativePackedCompilerTM D) pad
    (∃ C : RawCircuit, C.encode.length ≤ budget.eval packet.length ∧
      ∀ t m a v, NativeFits w t m a →
        (invariantOfCode (k:=k) raw w C t m a v = true ↔
          ActualTraceInv raw.toTM (rawCompilerCheckpoint D junk) t m a v)) →
    packet ∈ uniformCompactLanguage phaseReader k budget := by
  dsimp only
  rintro ⟨C,hc,hExact⟩
  apply (uniformCompactLanguage_faithful D k pad phaseReader budget hfit hphase).mpr
  refine ⟨C,hc,?_⟩
  let raw := fixedNativeDesc D
  let desc := encodeDesc raw
  let junk := List.replicate pad false
  let total := (desc++junk).length.bits
  let d := 2^(uniformShortClockExp k desc total)
  let B := compactPacketRadius k desc total
  let w := uniformShortClockWidth raw.w k desc total
  have hW : B+d < 2^w := (uniformShortClock_fits raw.w k desc total).1
  have hm : metaAtMost B (viewMeta (rawCompilerCheckpoint D junk)) := fixedNativeRadius_heads D k junk
  intro row _
  exact indexedTrace_all_raw_tests raw.toTM (rawCompilerCheckpoint D junk) f B d T w
    (nativeTrialDecodeState raw) (invariantOfCode (k:=k) raw w C) hk hm hW hr hh hn hExact row

end PNPBlueprint.FixedAlternation.NativeSafety