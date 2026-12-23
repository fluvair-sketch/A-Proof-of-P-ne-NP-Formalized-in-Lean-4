import PNPBlueprint.SingleClockWitnessCircuitFP
import PNPBlueprint.SingleClockFiniteRowEnumeration

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.CircuitCode

/-- The native forbidden-row ABI ends with two unused writable-head
symbols (four bits). A witness's primary inputs see only the real row
payload: time, state, heads, addresses and the k visible values. -/
def forbiddenRowWitnessBits (z : List Bool) : List Bool :=
  (z.drop 2).take (z.length-6)

theorem forbiddenRowWitnessBits_mem_FP : forbiddenRowWitnessBits ∈ FP := by
  have hd : (fun z : List Bool => z.drop 2) ∈ FP :=
    drop_mem_FP id_mem_FP (UnaryFn.const 2)
  have hn : UnaryFn (fun z : List Bool => z.length-6) :=
    (UnaryFn.length id_mem_FP).sub (UnaryFn.const 6)
  exact take_mem_FP hd hn

theorem forbiddenRowWitnessBits_of_parts (payload endSlots : List Bool) (h : endSlots.length = 4) :
    forbiddenRowWitnessBits ([true,false]++payload++endSlots) = payload := by
  unfold forbiddenRowWitnessBits
  have hl : ([true,false]++payload++endSlots).length-6 = payload.length := by
    simp [h]
  rw [hl]
  change (payload++endSlots).take payload.length = payload
  exact List.take_left

def rawForbidCallABI (code row : List Bool) : List Bool :=
  pair code (forbiddenRowWitnessBits row)

/-- Calls the verified multitape FP circuit evaluator on actual raw
forbid-query bytes, after projecting the specified native row fields.
Invalid input pairs or non-forbid tags produce no output bit. -/
def rawForbidWitnessCall (z : List Bool) : List Bool :=
  if canonicalCircuitPair z ∧ (pairSnd z).take 2 = [true,false] then
    strictCircuitResult (rawForbidCallABI (pairFst z) (pairSnd z))
  else []

theorem rawForbidWitnessCall_mem_FP : rawForbidWitnessCall ∈ FP := by
  have htake : (fun z => (pairSnd z).take 2) ∈ FP :=
    take_mem_FP pairSnd_mem_FP (UnaryFn.const 2)
  have hlen : FPPred (fun z => ((pairSnd z).take 2).length = 2) :=
    FPPred.eq (UnaryFn.length htake) (UnaryFn.const 2)
  have htag0 := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  have htag1 := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 1)
  have htag : FPPred (fun z => (pairSnd z).take 2 = [true,false]) := by
    apply (hlen.and (htag0.and htag1.not)).of_iff
    intro z
    cases (pairSnd z) with
    | nil => simp
    | cons b bs =>
      cases bs with
      | nil => simp
      | cons c tail => cases b <;> cases c <;> simp
  have habi : (fun z => rawForbidCallABI (pairFst z) (pairSnd z)) ∈ FP :=
    mem_FP_pair pairFst_mem_FP (mem_FP_comp pairSnd_mem_FP forbiddenRowWitnessBits_mem_FP)
  exact (canonicalCircuitPair_FP.and htag).ite_mem_FP
    (mem_FP_comp habi strictCircuitResult_mem_FP) (constFn_mem_FP [])

theorem rawForbidWitnessCall_complete (c : RawCircuit) (payload suffix : List Bool) (bit : Bool)
    (hpadding : suffix.length = 4) (heval : c.eval? payload = some bit) :
    rawForbidWitnessCall (pair c.encode ([true,false]++payload++suffix)) = [bit] := by
  have hcanon : canonicalCircuitPair (pair c.encode ([true,false]++payload++suffix)) := by
    simp [canonicalCircuitPair]
  have htag : ([true,false]++payload++suffix).take 2 = [true,false] := rfl
  simp only [rawForbidWitnessCall,hcanon,pairSnd_pair,htag,and_true,if_true,pairFst_pair,
    rawForbidCallABI,forbiddenRowWitnessBits_of_parts _ _ hpadding]
  exact strictCircuitResult_complete c payload bit heval

#print axioms rawForbidWitnessCall_mem_FP
#print axioms rawForbidWitnessCall_complete

/-- Guard for the exact dynamic-width row ABI. Width/arity are supplied
in unary for syntax only, not as exponentially large binary indices. -/
def rawForbidWidth (z : List Bool) := (pairFst (pairFst z)).length
def rawForbidK (z : List Bool) := (pairSnd (pairFst z)).length
def rawForbidRow (z : List Bool) := pairSnd (pairSnd z)

def rawForbidWidthOK (z : List Bool) : Prop :=
  canonicalCircuitPair z ∧ canonicalCircuitPair (pairFst z) ∧
  ((pairFst (pairFst z)).takeWhile id).length = rawForbidWidth z ∧
  ((pairSnd (pairFst z)).takeWhile id).length = rawForbidK z ∧
  (rawForbidRow z).length = trialBitLength (rawForbidK z) (rawForbidWidth z)

instance (z : List Bool) : Decidable (rawForbidWidthOK z) := by
  unfold rawForbidWidthOK
  infer_instance

theorem rawForbidWidthOK_FP : FPPred rawForbidWidthOK := by
  have bw : (fun z => pairFst (pairFst z)) ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have bk : (fun z => pairSnd (pairFst z)) ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hw : UnaryFn rawForbidWidth := UnaryFn.length bw
  have hk : UnaryFn rawForbidK := UnaryFn.length bk
  have hrow : rawForbidRow ∈ FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have hlen : UnaryFn (fun z => trialBitLength (rawForbidK z) (rawForbidWidth z)) := by
    have a := (UnaryFn.const 2).add ((UnaryFn.const 5).mul hw)
    have b := a.add (hk.mul (hw.add (UnaryFn.const 1)))
    exact b.add ((UnaryFn.const 2).mul (hk.add (UnaryFn.const 2)))
  exact canonicalCircuitPair_FP.and ((canonicalCircuitPair_FP.comp pairFst_mem_FP).and
    ((FPPred.eq (UnaryFn.leadingTrueLength bw) hw).and
      ((FPPred.eq (UnaryFn.leadingTrueLength bk) hk).and
        (FPPred.eq (UnaryFn.length hrow) hlen))))

def auditedRawForbidWitnessCall (z : List Bool) : List Bool :=
  if rawForbidWidthOK z then rawForbidWitnessCall (pairSnd z) else []

theorem auditedRawForbidWitnessCall_mem_FP : auditedRawForbidWitnessCall ∈ FP :=
  rawForbidWidthOK_FP.ite_mem_FP
    (mem_FP_comp pairSnd_mem_FP rawForbidWitnessCall_mem_FP) (constFn_mem_FP [])

#print axioms auditedRawForbidWitnessCall_mem_FP


theorem rawForbidWitnessCall_sound (z : List Bool) (bit : Bool)
    (h : rawForbidWitnessCall z = [bit]) :
    ∃ c : RawCircuit, ∃ row,
      z = pair c.encode row ∧ row.take 2 = [true,false] ∧
      c.eval? (forbiddenRowWitnessBits row) = some bit := by
  have hv : canonicalCircuitPair z ∧ (pairSnd z).take 2 = [true,false] := by
    by_contra he
    simp [rawForbidWitnessCall,he] at h
  unfold rawForbidWitnessCall at h
  rw [if_pos hv] at h
  obtain ⟨c,w,hpair,hev⟩ := strictCircuitResult_sound _ _ h
  have hc := congrArg pairFst hpair
  have hw := congrArg pairSnd hpair
  simp only [rawForbidCallABI,pairFst_pair,pairSnd_pair] at hc hw
  exact ⟨c,pairSnd z,hv.1.trans (congrArg (fun l => pair l (pairSnd z)) hc),
    hv.2,hw.symm ▸ hev⟩

theorem auditedRawForbidWitnessCall_complete (w k : Nat)
    (c : RawCircuit) (payload suffix : List Bool) (bit : Bool)
    (hp : payload.length+6 = trialBitLength k w) (hs : suffix.length = 4)
    (hv : c.eval? payload = some bit) :
    auditedRawForbidWitnessCall
      (pair (pair (List.replicate w true) (List.replicate k true))
        (pair c.encode ([true,false]++payload++suffix))) = [bit] := by
  let row := [true,false]++payload++suffix
  let hdr := pair (List.replicate w true) (List.replicate k true)
  have hL (n : Nat) : ((List.replicate n true).takeWhile id).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ] using congrArg Nat.succ ih
  have ht : rawForbidWidthOK (pair hdr (pair c.encode row)) := by
    simp only [rawForbidWidthOK,canonicalCircuitPair,pairFst_pair,pairSnd_pair,
      rawForbidRow,rawForbidWidth,rawForbidK,hdr,hL,List.length_replicate,true_and]
    simp [row,hs]
    omega
  rw [auditedRawForbidWitnessCall,if_pos ht,pairSnd_pair]
  exact rawForbidWitnessCall_complete c payload suffix bit hs hv

#print axioms rawForbidWitnessCall_sound
#print axioms auditedRawForbidWitnessCall_complete


theorem auditedRawForbidWitnessCall_sound (z : List Bool) (bit : Bool)
    (h : auditedRawForbidWitnessCall z = [bit]) :
    ∃ c : RawCircuit, ∃ row : List Bool,
      pairSnd z = pair c.encode row ∧
      row.length = trialBitLength (rawForbidK z) (rawForbidWidth z) ∧
      row.take 2 = [true,false] ∧
      c.eval? (forbiddenRowWitnessBits row) = some bit := by
  have hv : rawForbidWidthOK z := by
    by_contra hf
    simp [auditedRawForbidWitnessCall,hf] at h
  unfold auditedRawForbidWitnessCall at h
  rw [if_pos hv] at h
  obtain ⟨c,row,hpair,htag,hev⟩ := rawForbidWitnessCall_sound (pairSnd z) bit h
  have hl := hv.2.2.2.2
  rw [rawForbidRow,hpair,pairSnd_pair] at hl
  exact ⟨c,row,hpair,hl,htag,hev⟩

#print axioms auditedRawForbidWitnessCall_sound

end PNPBlueprint.FixedAlternation.NativeSafety
