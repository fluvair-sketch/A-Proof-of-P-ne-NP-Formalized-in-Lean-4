import OwnSelect
import OwnReach

/-! The original compiler checkpoint for arbitrary padding. The only
row needed to extract the supplied bytes as an actual circuit is an
INIT row with two different work addresses. -/
namespace CoastlineQ.Own.Select
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open Quant (Packet)
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (pad : ℕ)

def packet : Packet :=
  ⟨machine A,Shore.span A pad,Shore.lengthBound A pad,rawCompilerCheckpoint A (Shore.suffix pad),
   Coast.Native.nativeTrialDecodeState (machine A)⟩

theorem codec : Quant.Stop.Codec (packet A pad) := by
  refine ⟨Nat.lt_of_succ_le (le_max_left _ _),?_⟩
  change ∀ s : (machine A).toTM.Q, Coast.Native.nativeTrialDecodeState (machine A) s.val = some s
  intro s
  rw [Coast.Native.nativeTrialDecodeState,dite_eq_left s.isLt]
  exact congrArg some (Fin.ext rfl)

theorem space : ∃ b, Coast.Native.metaAtMost b (Coast.Native.viewMeta (packet A pad).cfg) ∧
    b+(packet A pad).d < 2^(packet A pad).w := by
  let desc := encodeDesc (machine A)
  exact ⟨compactPacketRadius 2 desc (Shore.total A pad),
    fixedNativeRadius_heads A 2 (Shore.suffix pad),
    (uniformShortClock_fits (machine A).w 2 desc (Shore.total A pad)).1⟩

private theorem first_zero {r : List Bool} (h : (r.drop 0).take 2 = [false,false]) : keep r := by
  cases r with
  | nil => rfl
  | cons b r =>
    change b = false
    exact (List.cons.inj h).1

private theorem bytes (code payload : List Bool)
    (bit : (strictCircuitResult (pair code payload)).head?.getD false = true) :
    ∃ C : RawCircuit, code = C.encode := by
  let x := pair code payload
  have short : (strictCircuitResult x).length ≤ 1 := by
    unfold strictCircuitResult checkedCircuitInnerResult
    split
    · split <;> simp
    simp
  change (strictCircuitResult x).head?.getD false = true at bit
  cases e : strictCircuitResult x with
  | nil => simp [e] at bit
  | cons b r =>
    have empty : r = [] := by
      rw [e] at short
      exact List.length_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_of_succ_le_succ short))
    subst r
    obtain ⟨C,_,pairing,_⟩ := strictCircuitResult_sound _ _ e
    exact ⟨C,by simpa only [x,pairFst_pair] using congrArg pairFst pairing⟩

set_option maxHeartbeats 1600000 in
theorem extract (code : List Bool) (h : ∀ r : List Bool,
    r.length = Shore.width (Shore.page A pad) → keep r →
      Shore.rawTest (Shore.page A pad) code r = [true]) :
    ∃ C : RawCircuit, code = C.encode := by
  let D := machine A
  let desc := encodeDesc D
  let total := Shore.total A pad
  let w := uniformShortClockWidth D.w 2 desc total
  let d := 2^uniformShortClockExp 2 desc total
  let B := compactPacketRadius 2 desc total
  let a : Fin 2 → Writable := fun i => .work i.val
  have legal : trialAtMost B d (.initial a : Trial 2 D.toTM.Q) := by
    intro i
    change i.val ≤ B+d
    exact ((Nat.le_of_lt i.isLt).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
  obtain ⟨r,len,dec⟩ := nativeTrialCodecCovers D B d (.initial a) legal
  have eq : w = nativeTrialWidth D B d := uniformShortWidth_original D 2 desc total
  rw [← eq] at len dec
  have tag := (rawInitTagOK_exact D w 2 r).mpr ⟨a,dec⟩
  have yes := h r (len.trans (Shore.packet_length A pad).symm) (first_zero tag.2)
  unfold Shore.rawTest Shore.page uniformCompactWorker selfPacket selfPadded selfDesc at yes
  simp only [pairFst_pair,pairSnd_pair] at yes
  change virtualTrialDispatcher (uniformShortClockWidth (rawStepPrefixWidth desc) 2 desc total)
    2 (rawStepPrefixWidth desc) code (actualMeteredPhaseWord desc)
    (uniformShortDeadlineBits (rawStepPrefixWidth desc) 2 desc total) desc total r = [true] at yes
  rw [show rawStepPrefixWidth desc = D.w from Shore.known D] at yes
  have init : virtualInitArm w 2 code (actualMeteredPhaseWord desc) desc total r = [true] := by
    unfold virtualTrialDispatcher at yes
    rw [ite_eq_left tag] at yes
    exact yes
  have inj : distinctB (initialAddr (k := 2) w r) = true := by
    rw [← decoded_initial_addr _ r a dec,distinctB_correct]
    intro i k e
    exact Fin.ext (Writable.work.inj e)
  unfold virtualInitArm at init
  rw [ite_eq_left ((initGuard_exact w code r len).mpr inj)] at init
  exact bytes code (virtualInitPayload w 2 (actualMeteredPhaseWord desc) desc total r)
    (List.cons.inj init).1

end
end CoastlineQ.Own.Select
#print axioms CoastlineQ.Own.Select.codec
#print axioms CoastlineQ.Own.Select.space
#print axioms CoastlineQ.Own.Select.extract
