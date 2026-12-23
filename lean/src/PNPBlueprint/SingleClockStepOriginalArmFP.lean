import PNPBlueprint.SingleClockStepSuccessorFP
import PNPBlueprint.SingleClockStepGuardedKeepFP
import PNPBlueprint.SingleClockStepOriginalGuardFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

def stepActiveLiteral (w k u : Nat) (desc deadline row : List Bool) : Prop :=
  nativeBinaryLess (slotSlice row 2 w) deadline ∧
    slotSlice row (2+w) w ≠ leftPad w (nativeHaltLiteral u desc) ∧
    rawForbidDistinct (initGuardPacket w k [] row) ∧ stepOldConsistent w k row

theorem stepActiveLiteral_FP {W K U : List Bool → Nat} {desc deadline row : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hu : UnaryFn U)
    (hd : desc ∈ FP) (ht : deadline ∈ FP) (hr : row ∈ FP) :
    FPPred (fun z => stepActiveLiteral (W z) (K z) (U z) (desc z) (deadline z) (row z)) := by
  have hlt := nativeBinaryLess_FP (slotSlice_mem_FP hr (UnaryFn.const 2) hw) ht
  have hne := (nativeStepWordEq_FP (slotSlice_mem_FP hr ((UnaryFn.const 2).add hw) hw)
    (leftPad_mem_FP hw (nativeHaltLiteral_mem_FP hu hd))).not
  have hp : (fun z => initGuardPacket (W z) (K z) [] (row z)) ∈ FP :=
    Cobham.pairFn_mem_FP (Cobham.pairFn_mem_FP hw.mem_FP hk.mem_FP)
      (Cobham.pairFn_mem_FP (constFn_mem_FP []) hr)
  have hdist := rawForbidDistinct_FP.comp hp
  exact hlt.and (hne.and (hdist.and (stepOldConsistent_FP hw hk hr)))

theorem stepActiveLiteral_exact {k w t : Nat} (D : TMDesc) (d : Nat) (row : List Bool)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hwu : D.w≤w) (wf : D.WF) (hd : d<2^w)
    (hs : decodeTrialBits w (nativeTrialDecodeState D) row = some (.closure t m a v)) :
    stepActiveLiteral w k D.w (encodeDesc D) (Nat.toBits w d) row ↔
      t<d ∧ m.state≠D.toTM.qhalt ∧ distinctB (initialAddr (k:=k) w row) = true ∧
        consistentB (keepOldAddr (k:=k) w row) (closureOldAddressed (k:=k) w row) = true := by
  have hl : row.length=trialBitLength k w := by
    by_contra h
    simp [decodeTrialBits,h] at hs
  have hlen (i : Nat) (hi : i+w≤row.length) : (slotSlice row i w).length=w := by
    simp only [slotSlice,List.length_take,List.length_drop]
    omega
  obtain ⟨ht,hh,_,_,_,_,_⟩ := closure_decoded_original_fields _ row t m a v hs
  have htime : (slotSlice row 2 w).length=w := hlen _ (by unfold trialBitLength at hl; omega)
  have hstate : (slotSlice row (2+w) w).length=w := hlen _ (by unfold trialBitLength at hl; omega)
  have hq : readNatField row (2+w) w = m.state.val := by
    unfold nativeTrialDecodeState at hh
    split at hh
    · exact congrArg Fin.val (Option.some.inj hh)
    · contradiction
  have hhalt : D.toTM.qhalt.val = D.qhalt := by
    simp [TMDesc.toTM,Nat.min_eq_left wf.qhalt_lt.le]
  have hqbits : slotSlice row (2+w) w = Nat.toBits w m.state.val := by
    have H := Nat.toBits_fromBits (slotSlice row (2+w) w)
    rw [hstate] at H
    change Nat.toBits w (readNatField row (2+w) w) = _ at H
    rw [hq] at H
    exact H.symm
  have qfit : m.state.val < 2^w := by
    rw [← hq]
    unfold readNatField
    exact (Nat.fromBits_lt_pow_length _).trans_le
      (Nat.pow_le_pow_right (by decide) (by simp [List.length_take]))
  have hfit : D.qhalt < 2^w := wf.qhalt_lt.trans_le (Nat.pow_le_pow_right (by decide) hwu)
  have hnat : Nat.toBits w m.state.val=Nat.toBits w D.qhalt ↔ m.state=D.toTM.qhalt := by
    constructor
    · intro h
      have eq := congrArg Nat.fromBits h
      rw [Nat.fromBits_toBits qfit,Nat.fromBits_toBits hfit,← hhalt] at eq
      exact Fin.ext eq
    · intro h
      rw [h,hhalt]
  obtain ⟨ha,hv⟩ := keepOldAddr_exact D w t row m a v hs
  have hclock : nativeBinaryLess (slotSlice row 2 w) (Nat.toBits w d) ↔ t < d := by
    rw [nativeBinaryLess_exact,htime,Nat.length_toBits,Nat.fromBits_toBits hd]
    change (w=w ∧ readNatField row 2 w < d) ↔ t < d
    rw [← ht]
    simp
  have hst : slotSlice row (2+w) w ≠ leftPad w (nativeHaltLiteral D.w (encodeDesc D)) ↔
      m.state ≠ D.toTM.qhalt := by
    rw [nativeHaltLiteral_exact,leftPad_toBits _ (by simpa only [Nat.length_toBits] using hwu),
      Nat.fromBits_toBits wf.qhalt_lt,hqbits]
    exact not_congr hnat
  have hcon : stepOldConsistent w k row ↔ consistentB (keepOldAddr (k:=k) w row) (closureOldAddressed (k:=k) w row) = true := by
    rw [stepOldConsistent_exact D row m a v hs,ha,hv]
  exact hclock.and (hst.and ((initGuard_exact w [] row hl).and hcon))

noncomputable def stepOriginalFieldsCall (w k u : Nat)
    (code desc deadline input row : List Bool) : List Bool :=
  @ite _ (stepActiveLiteral w k u desc deadline row ∧ allGuardedKeepPass w k code row)
    (Classical.propDecidable _)
    [(strictCircuitResult (pair code (stepSuccessorLiteral w k u desc input row))).head?.getD false]
    [true]

theorem stepOriginalFieldsCall_mem_FP {W K U : List Bool → Nat}
    {code desc deadline input row : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hu : UnaryFn U)
    (hc : code ∈ FP) (hd : desc ∈ FP) (ht : deadline ∈ FP)
    (hi : input ∈ FP) (hr : row ∈ FP) :
    (fun z => stepOriginalFieldsCall (W z) (K z) (U z)
      (code z) (desc z) (deadline z) (input z) (row z)) ∈ FP := by
  classical
  have he := mem_FP_comp
    (Cobham.pairFn_mem_FP hc (stepSuccessorLiteral_mem_FP hw hk hu hd hi hr))
    strictCircuitResult_mem_FP
  have hres : (fun z => [(strictCircuitResult (pair (code z)
      (stepSuccessorLiteral (W z) (K z) (U z) (desc z) (input z) (row z)))).head?.getD false]) ∈ FP :=
    mem_FP_of_eq (getBit_mem_FP he (UnaryFn.const 0)) (fun z => by
      dsimp only [Function.comp_apply]
      cases strictCircuitResult (pair (code z)
        (stepSuccessorLiteral (W z) (K z) (U z) (desc z) (input z) (row z))) <;> rfl)
  refine mem_FP_of_eq
    (((stepActiveLiteral_FP hw hk hu hd ht hr).and (allGuardedKeepPass_FP hw hk hc hr)).ite_mem_FP
      hres (constFn_mem_FP [true])) ?_
  intro z
  unfold stepOriginalFieldsCall
  by_cases h : stepActiveLiteral (W z) (K z) (U z) (desc z) (deadline z) (row z) ∧
      allGuardedKeepPass (W z) (K z) (code z) (row z)
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]

theorem stepOriginalFieldsCall_exact {k w t : Nat} (D : TMDesc) (d : Nat) (input row : List Bool)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (code : RawCircuit) (hwu : D.w≤w) (wf : D.WF) (hd : d<2^w)
    (hs : decodeTrialBits w (nativeTrialDecodeState D) row = some (.closure t m a v)) :
    stepOriginalFieldsCall w k D.w code.encode (encodeDesc D) (Nat.toBits w d) input row =
      [closureGuardedRawCircuit (k:=k) D input row w d t m code] := by
  classical
  have hl : row.length=trialBitLength k w := by
    by_contra h
    simp [decodeTrialBits,h] at hs
  unfold stepOriginalFieldsCall
  rw [propext ((stepActiveLiteral_exact D d row m a v hwu wf hd hs).and
    (allGuardedKeepPass_exact w row code hl)),initStrictHead_exact,
      stepSuccessorLiteral_exact D input row m a v hwu wf hs]
  unfold closureGuardedRawCircuit
  by_cases h : t<d ∧ m.state≠D.toTM.qhalt ∧ distinctB (initialAddr (k:=k) w row) = true ∧
      consistentB (keepOldAddr (k:=k) w row) (closureOldAddressed (k:=k) w row) = true
  · cases hk : keepsByRawCircuit (k:=k) w row code <;> simp [h,hk]
  · simp [h]

#print axioms stepActiveLiteral_FP
#print axioms stepActiveLiteral_exact
#print axioms stepOriginalFieldsCall_mem_FP
#print axioms stepOriginalFieldsCall_exact
end PNPBlueprint.FixedAlternation.NativeSafety
