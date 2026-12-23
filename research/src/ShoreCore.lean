import ShoreTrial
import ShoreProbe
import PNPBlueprint.SingleClockUniformCompactAlternation

/-! Bind the unmodified outside dispatcher of actualCompactQ to
the native test at the virtual terminal heads. The actual input
tape in this literal family has empty junk. -/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open Coast.Native (Park short N wires deadline checkpoint)
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}

/- Source: SingleClockNativeOneCodeChecker.lean, lines 9–20
   Original bodies, local namespace. -/
private theorem initial_flatten_slices {A : Type} (row : List A) (w n : Nat) :
    (row.take (n*w)) = (List.ofFn fun i : Fin n => (row.drop (i.val*w)).take w).flatten := by
  induction n generalizing row with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)*w=w+n*w by rw [Nat.succ_mul,Nat.add_comm],List.take_add,List.ofFn_succ,List.flatten_cons,
      ih (row.drop w)]
    simp only [Fin.val_zero,zero_mul,List.drop_zero,Fin.val_succ,List.drop_drop]
    congr 2
    apply congrArg (List.ofFn (n:=n))
    funext i
    rw [show w+i.val*w = (i.val+1)*w by rw [Nat.succ_mul,Nat.add_comm]]

theorem initial (D : TMDesc) (row : Bits) (a : Fin 2 → Writable)
    (r : decodeTrialBits w (nativeTrialDecodeState D) row=some (.initial a)) :
    checkpointInitialPayload w 2 D.toTM.qstart.val (encodeDesc D) [] row =
    keepTypedQuery w (typedInvHeader D w 0 (viewMeta (checkpoint D))) a
      (fun i => viewCell (checkpoint D) (a i)) := by
  have l : row.length=trialBitLength 2 w := by
    unfold decodeTrialBits at r
    by_contra n;simp [n] at r
  have e := decoded_initial_addr _ _ _ r
  have b : 2+5*w+2*(w+1)≤row.length := by unfold trialBitLength at l;omega
  have f : ((row.drop (2+5*w)).take (2*(w+1))) =
      (List.ofFn fun i : Fin 2 => keepAddressBits w (initialAddr w row i)).flatten := by
    rw [initial_flatten_slices]
    simp only [List.drop_drop,decoded_addr_slice w row _ b]
  have g (i : Fin 2) : checkpointWritable (encodeDesc D) [] a i=viewCell (checkpoint D) (a i) := by
    cases k : a i <;> simp only [checkpointWritable,k,viewCell,List.append_nil] <;> rfl
  unfold checkpointInitialPayload keepTypedQuery typedInvHeader
  dsimp only
  rw [f,←e]
  simp only [g,List.append_nil];rfl

theorem literal_dispatch (D : TMDesc) (w d : ℕ) (C : RawCircuit) (row : Bits) :
    rawOneCodeCore 2 D (encodeDesc D) [] row w d D.toTM.qstart.val C =
    testTrialBits D.toTM (checkpoint D) d w (nativeTrialDecodeState D)
      (invariantOfCode (k:=2) D w C) row := by
  unfold rawOneCodeCore
  rw [List.append_nil]
  cases r : decodeTrialBits (k:=2) w (nativeTrialDecodeState D) row with
  | none => simp only [testTrialBits,r]
  | some z =>
    rw [testTrialBits_valid _ _ _ _ _ _ _ _ r]
    cases z with
    | initial a =>
      rw [initial D row a r]
      have t := decoded_initial_addr _ row a r
      simp only [testTrial,invariantOfCode,t]
    | closure t m a v =>
      exact (closure_code_exact D (checkpoint D) _ row w d t m a v C rfl r).trans
        (testTrialBits_valid _ _ _ _ _ _ _ _ r)
    | forbid t m a v =>
      obtain ⟨s,f⟩ := forbid_payload_original _ row t m a v r
      simp only [forbidRawArm,testTrial,invariantOfCode,s,f]

theorem valid_packet (D : TMDesc) : uniformCompactDomain (short D) := by
  simpa only [short,List.replicate_zero,List.append_nil] using uniformCompactDomain_encoded D 0
theorem known (D : TMDesc) : rawStepPrefixWidth (encodeDesc D) = D.w := by
  simpa only [List.append_nil] using rawStepPrefixWidth_exact D []
theorem depth (D : TMDesc) :
    uniformShortClockWidth D.w 2 (encodeDesc D) (encodeDesc D).length.bits=wires D :=
  (Coast.Native.sizes D).2.2.1
theorem time (D : TMDesc) :
    2^uniformShortClockExp 2 (encodeDesc D) (encodeDesc D).length.bits=deadline D :=
  congrArg (fun n => 2^n) (Coast.Native.sizes D).2.1
theorem shape (D : TMDesc) : uniformCompactRowLength 2 (short D)=trialBitLength 2 (wires D) := by
  rw [uniformCompactRowLength,short,pairFst_pair,pairSnd_pair,known,depth]

set_option maxHeartbeats 1200000 in
theorem checker (h : Starts D) (C : RawCircuit) (row : Bits) :
    uniformCompactWorker actualMeteredPhaseWord 2 (pair (pair (short D) C.encode) row) =
    [Coast.Native.testTrialBits D.toTM (checkpoint D) (deadline D) (wires D)
      (Coast.Native.nativeTrialDecodeState D)
      (Coast.Native.invariantOfCode (k:=2) D (wires D) C) row] := by
  let x := encodeDesc D
  let y := x.length.bits
  have e : virtualTrialDispatcher (wires D) 2 D.w C.encode (actualMeteredPhaseWord x)
      (Nat.toBits (wires D) (deadline D)) x y row =
      [rawOneCodeCore 2 D x [] row (wires D) (deadline D) D.toTM.qstart.val C] := by
    have r := virtualTrialDispatcher_exact D (wires D) 2 0 C.encode (actualMeteredPhaseWord x)
      (Nat.toBits (wires D) (deadline D)) row
    simp only [List.replicate_zero,List.append_nil] at r
    have v := rawOriginalTrialDispatcher_exact D (wires D) 2 (deadline D)
      (actualMeteredPhaseWord (encodeDesc D)) [] row C h.legal (Coast.Native.state_fits _).le
      (phase h).1 (by have := Coast.Native.time_fits D;omega)
    rw [(phase h).2] at v
    simp only [List.append_nil] at v
    exact r.trans v
  unfold uniformCompactWorker short
  simp only [pairFst_pair,pairSnd_pair,known,depth,
    (uniformShortClock_fits D.w 2 (encodeDesc D) (encodeDesc D).length.bits).2,time]
  exact e.trans (congrArg (fun b => [b]) ((literal_dispatch _ _ _ _ _).trans (core _ _ _ _ _ _)))
end
end KnotRoundTrip.Next.Shore
