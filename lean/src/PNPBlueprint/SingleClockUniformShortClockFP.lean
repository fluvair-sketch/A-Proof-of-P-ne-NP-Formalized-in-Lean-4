import PNPBlueprint.SingleClockCompactOwnAlternationFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

def uniformShortClockExp (k : Nat) (desc total : List Bool) : Nat :=
  compactPacketRadius k desc total + (pair desc total).length + 1

def uniformShortClockWidth (u k : Nat) (desc total : List Bool) : Nat :=
  max (u+1) (uniformShortClockExp k desc total + 1)

/-- A uniform deadline sufficient to dominate every fixed polynomial on
cofinal own descriptors, represented in binary without allocating unary T. -/
def uniformShortDeadlineBits (u k : Nat) (desc total : List Bool) : List Bool :=
  leftPad (uniformShortClockWidth u k desc total)
    (true :: List.replicate (uniformShortClockExp k desc total) false)

theorem uniformShortClockExp_unary {K : List Bool → Nat} {d n : List Bool → List Bool}
    (hk : UnaryFn K) (hd : d ∈ FP) (hn : n ∈ FP) :
    UnaryFn (fun z => uniformShortClockExp (K z) (d z) (n z)) :=
  ((compactPacketRadius_unary hk hd hn).add (UnaryFn.length (Cobham.pairFn_mem_FP hd hn))).add
    (UnaryFn.const 1)

theorem uniformShortClockWidth_unary {U K : List Bool → Nat} {d n : List Bool → List Bool}
    (hu : UnaryFn U) (hk : UnaryFn K) (hd : d ∈ FP) (hn : n ∈ FP) :
    UnaryFn (fun z => uniformShortClockWidth (U z) (K z) (d z) (n z)) :=
  (hu.add (UnaryFn.const 1)).max ((uniformShortClockExp_unary hk hd hn).add (UnaryFn.const 1))

theorem uniformShortDeadlineBits_mem_FP {U K : List Bool → Nat} {d n : List Bool → List Bool}
    (hu : UnaryFn U) (hk : UnaryFn K) (hd : d ∈ FP) (hn : n ∈ FP) :
    (fun z => uniformShortDeadlineBits (U z) (K z) (d z) (n z)) ∈ FP :=
  leftPad_mem_FP (uniformShortClockWidth_unary hu hk hd hn)
    (mem_FP_comp ((uniformShortClockExp_unary hk hd hn).replicate_mem_FP false) (Cobham.cons_mem_FP true))

private theorem uniformZerosVal (n : Nat) : Nat.fromBits (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,Nat.fromBits,ih]

theorem uniformShortClock_fits (u k : Nat) (desc total : List Bool) :
    let e := uniformShortClockExp k desc total
    let w := uniformShortClockWidth u k desc total
    let B := compactPacketRadius k desc total
    B+2^e < 2^w ∧ uniformShortDeadlineBits u k desc total = Nat.toBits w (2^e) := by
  dsimp only
  let e := uniformShortClockExp k desc total
  let w := uniformShortClockWidth u k desc total
  change compactPacketRadius k desc total+2^e < 2^w ∧ _ = Nat.toBits w (2^e)
  have hE : e+1 ≤ w := le_max_right _ _
  have hb : compactPacketRadius k desc total ≤ e := by unfold e uniformShortClockExp; omega
  have hlt := hb.trans_lt (Nat.lt_pow_self (n:=e) (a:=2) (by decide))
  have hf : compactPacketRadius k desc total + 2^e < 2^(e+1) := by
    rw [Nat.pow_succ]; omega
  refine ⟨hf.trans_le (Nat.pow_le_pow_right (by decide) hE),?_⟩
  change leftPad w (true :: List.replicate e false) = _
  rw [leftPad_toBits _ (by simpa only [List.length_cons,List.length_replicate] using hE)]
  simp [Nat.fromBits,uniformZerosVal]

/-- Stronger than just a compact number format: any given binary deadline
up to the packet's own length in bits is dominated. -/
theorem uniformShortClock_dominates_binary (k : Nat) (desc total boundLE : List Bool)
    (h : boundLE.length ≤ (pair desc total).length) :
    Nat.fromBitsLE boundLE < 2^(uniformShortClockExp k desc total) := by
  have H := Nat.fromBits_lt_pow_length boundLE.reverse
  rw [List.length_reverse] at H
  apply H.trans_le
  apply Nat.pow_le_pow_right (by decide)
  unfold uniformShortClockExp
  omega

/-- All original verifier stages are uniform once a deterministic phase reader
is supplied. This is an explicit function parameter, not an extra quantifier
over certificates. The fixed p parameter has been removed from the worker. -/
noncomputable def uniformCompactWorker (phaseReader : List Bool → List Bool) (k : Nat)
    (z : List Bool) : List Bool :=
  let packet := pairFst (pairFst z)
  let desc := pairFst packet
  let total := pairSnd packet
  let u := rawStepPrefixWidth desc
  let w := uniformShortClockWidth u k desc total
  virtualTrialDispatcher w k u (pairSnd (pairFst z)) (phaseReader desc)
    (uniformShortDeadlineBits u k desc total) desc total (pairSnd z)

theorem uniformCompactWorker_mem_FP {phaseReader : List Bool → List Bool}
    (hp : phaseReader ∈ FP) (k : Nat) : uniformCompactWorker phaseReader k ∈ FP := by
  have pkt := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hd := mem_FP_comp pkt pairFst_mem_FP
  have hn := mem_FP_comp pkt pairSnd_mem_FP
  have hu := rawStepPrefixWidth_unary hd
  have hk := UnaryFn.const k
  exact virtualTrialDispatcher_mem_FP (uniformShortClockWidth_unary hu hk hd hn) hk hu
    (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) (mem_FP_comp hd hp)
    (uniformShortDeadlineBits_mem_FP hu hk hd hn) hd hn pairSnd_mem_FP

theorem uniformShortWidth_original (D : TMDesc) (k : Nat) (desc total : List Bool) :
    uniformShortClockWidth D.w k desc total =
      nativeTrialWidth D (compactPacketRadius k desc total) (2^(uniformShortClockExp k desc total)) := by
  unfold uniformShortClockWidth nativeTrialWidth
  congr 1
  let B := compactPacketRadius k desc total
  let e := uniformShortClockExp k desc total
  change e+1=(B+2^e).size
  have hb : B ≤ e := by unfold B e uniformShortClockExp; omega
  have hlt := hb.trans_lt (Nat.lt_pow_self (n:=e) (a:=2) (by decide))
  have hu : B+2^e < 2^(e+1) := by rw [Nat.pow_succ]; omega
  have H1 := Nat.size_le.mpr hu
  have H2 := (Nat.lt_size (m:=e) (n:=B+2^e)).mpr (Nat.le_add_left _ _)
  omega

set_option maxHeartbeats 1200000 in
theorem uniformCompactWorker_canonical_exact {j : Nat} (D : TM j) (k pad : Nat)
    (phaseReader : List Bool → List Bool) (C : RawCircuit) (row : List Bool)
    (hfit : (phaseReader (encodeDesc (fixedNativeDesc D))).length ≤ (fixedNativeDesc D).w+1)
    (hphase : Nat.fromBits (phaseReader (encodeDesc (fixedNativeDesc D))) =
      (rawCompilerCheckpoint D []).state.val) :
    let raw := fixedNativeDesc D
    let junk := List.replicate pad false
    let desc := encodeDesc raw
    let total := (desc++junk).length.bits
    let w := uniformShortClockWidth raw.w k desc total
    let d := 2^(uniformShortClockExp k desc total)
    uniformCompactWorker phaseReader k
      (pair (pair (selfPacket (nativePackedCompilerTM D) pad) C.encode) row) =
      [rawOneCodeCore k raw desc junk row w d (rawCompilerCheckpoint D []).state.val C] := by
  dsimp only
  unfold uniformCompactWorker selfPacket selfPadded selfDesc
  simp only [pairFst_pair,pairSnd_pair]
  let raw := fixedNativeDesc D
  let junk := List.replicate pad false
  let desc := encodeDesc raw
  let total := (desc++junk).length.bits
  let w := uniformShortClockWidth raw.w k desc total
  let d := 2^(uniformShortClockExp k desc total)
  change virtualTrialDispatcher (uniformShortClockWidth (rawStepPrefixWidth desc) k desc total)
    k (rawStepPrefixWidth desc) C.encode (phaseReader desc)
    (uniformShortDeadlineBits (rawStepPrefixWidth desc) k desc total) desc total row = _
  have hu : rawStepPrefixWidth desc = raw.w := by simpa [desc] using rawStepPrefixWidth_exact raw []
  rw [hu,(uniformShortClock_fits raw.w k desc total).2]
  rw [virtualTrialDispatcher_exact raw w k pad C.encode (phaseReader desc) (Nat.toBits w d) row]
  have hd : d < 2^w :=
    (Nat.le_add_left _ _).trans_lt (uniformShortClock_fits raw.w k desc total).1
  have hW : raw.w ≤ w := (Nat.le_succ _).trans (le_max_left _ _)
  have hpad : (phaseReader desc).length ≤ w := hfit.trans (le_max_left _ _)
  rw [rawOriginalTrialDispatcher_exact raw w k d (phaseReader desc) junk row C
    (TM.descOfTM_wf (nativePackedCompilerTM D)) hW hpad hd, hphase]

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformShortDeadlineBits_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformShortClock_fits
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactWorker_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactWorker_canonical_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformShortWidth_original
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformShortClock_dominates_binary
