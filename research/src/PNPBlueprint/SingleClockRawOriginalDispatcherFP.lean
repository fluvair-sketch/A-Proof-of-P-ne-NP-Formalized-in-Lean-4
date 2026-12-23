import PNPBlueprint.SingleClockRawDescriptorCutFP
import PNPBlueprint.SingleClockParsedOneCodeChecker
import PNPBlueprint.SingleClockRawPhaseClassifiersFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

theorem forbidHeaderFields {k w : Nat} {Q : Type} (state : Nat → Option Q)
    (row : List Bool) (t : Nat) (m : Meta Q) (a : Fin k → Writable) (v : Fin k → Γ)
    (hr : decodeTrialBits w state row = some (.forbid t m a v)) :
    t = readNatField row 2 w ∧ state (readNatField row (2+w) w) = some m.state ∧
    m.inputHead = readNatField row (2+2*w) w ∧
    m.workHead = readNatField row (2+3*w) w ∧ m.outHead = readNatField row (2+4*w) w := by
  unfold decodeTrialBits at hr
  split at hr
  · simp at hr
  · dsimp only at hr
    split at hr
    all_goals try simp at hr
    all_goals
      cases hs : state (readNatField row (2+w) w) <;>
        simp [hs,Option.bind] at hr
    rcases hr with ⟨ht,hm,_,_⟩
    subst t
    subst m
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem forbidHeaderExact {k w t : Nat} (D : TMDesc) (row : List Bool)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k → Γ)
    (hlen : row.length = trialBitLength k w)
    (h : decodeTrialBits w (nativeTrialDecodeState D) row = some (.forbid t m a v)) :
    keepKnownHeader w row = typedInvHeader D w t m := by
  unfold trialBitLength at hlen
  obtain ⟨ht,hs,hi,hw,ho⟩ := forbidHeaderFields _ row t m a v h
  have hv := state_numeral_exact _ _ _ hs
  unfold keepKnownHeader typedInvHeader
  rw [ht,← hv,hi,hw,ho]
  rw [field_eq_bits _ 2 _ (by omega),field_eq_bits _ (2+w) _ (by omega),
    field_eq_bits _ (2+2*w) _ (by omega),field_eq_bits _ (2+3*w) _ (by omega),
    field_eq_bits _ (2+4*w) _ (by omega)]
  conv => lhs; rw [show 5*w = w+(w+(w+(w+w))) by omega]
  simp only [List.take_add,List.drop_drop]
  rw [show 2+w+w = 2+2*w by omega,show 2+2*w+w = 2+3*w by omega,
    show 2+3*w+w = 2+4*w by omega]
  simp only [List.append_assoc]

theorem forbidOmitWitnessExact {k w t : Nat} (D : TMDesc) (row : List Bool)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k → Γ)
    (hlen : row.length = trialBitLength k w)
    (h : decodeTrialBits w (nativeTrialDecodeState D) row = some (.forbid t m a v)) :
    keepPairLiteral w k k (k+1) row =
      keepTypedQuery w (typedInvHeader D w t m) (initialAddr (k:=k) w row)
        (fun i => closureOldAddressed w row (.inl i : Fin k ⊕ Bool)) := by
  let P : Fin (k+2) := ⟨k,by omega⟩
  let Q : Fin (k+2) := ⟨k+1,by omega⟩
  change keepPairLiteral w k P.val Q.val row = _
  rw [keepPairLiteral_exact _ _ _ _ hlen]
  have hidx : (fun i : Fin k => slot (skipTwo P Q i)) = Sum.inl := by
    funext i
    have hi := i.isLt
    simp [slot,skipTwo,skipTwoRaw,P,Q,hi]
  unfold keepRawQuery
  rw [forbidHeaderExact D row m a v hlen h]
  simp only [congrFun hidx,keepOldAddr]

/-- Evaluate the original retained code at the genuine forbid payload. Only
the existing guard conditions can veto, and missing outputs do not veto. -/
def rawForbidArmGuard (w k : Nat) (deadline halt row : List Bool) : Prop :=
  ¬ nativeBinaryLess deadline (slotSlice row 2 w) ∧
  slotSlice row (2+w) w = halt ∧
  rawForbidDistinct (initGuardPacket w k [] row) ∧ rawForbidDanger (initGuardPacket w k [] row)

noncomputable def rawForbidLiteralArm (w k : Nat)
    (code deadline halt row : List Bool) : List Bool :=
  @ite _ (rawForbidArmGuard w k deadline halt row) (Classical.propDecidable _)
    [!(strictCircuitResult (pair code (keepPairLiteral w k k (k+1) row))).head?.getD false]
    [true]

theorem rawForbidLiteralArm_mem_FP {W K : List Bool → Nat}
    {c d h r : List Bool → List Bool} (hw : UnaryFn W) (hk : UnaryFn K)
    (hc : c ∈ FP) (hd : d ∈ FP) (hh : h ∈ FP) (hr : r ∈ FP) :
    (fun z => rawForbidLiteralArm (W z) (K z) (c z) (d z) (h z) (r z)) ∈ FP := by
  classical
  have hp : (fun z => initGuardPacket (W z) (K z) [] (r z)) ∈ FP :=
    Cobham.pairFn_mem_FP (Cobham.pairFn_mem_FP (hw.replicate_mem_FP true) (hk.replicate_mem_FP true))
      (Cobham.pairFn_mem_FP (constFn_mem_FP []) hr)
  have hg := (nativeBinaryLess_FP hd (slotSlice_mem_FP hr (UnaryFn.const 2) hw)).not.and
    ((nativeStepWordEq_FP (slotSlice_mem_FP hr ((UnaryFn.const 2).add hw) hw) hh).and
      ((rawForbidDistinct_FP.comp hp).and (rawForbidDanger_FP.comp hp)))
  have he := mem_FP_comp
    (Cobham.pairFn_mem_FP hc (keepPairLiteral_mem_FP hw hk hk (hk.add (UnaryFn.const 1)) hr))
    strictCircuitResult_mem_FP
  have hb := FPPred.getBit he (UnaryFn.const 0)
  have hf := hg.ite_mem_FP (hb.ite_mem_FP (constFn_mem_FP [false]) (constFn_mem_FP [true]))
    (constFn_mem_FP [true])
  apply mem_FP_of_eq hf
  intro z
  dsimp only [Function.comp_apply]
  unfold rawForbidLiteralArm
  by_cases hg' : rawForbidArmGuard (W z) (K z) (d z) (h z) (r z)
  · have h := hg'
    unfold rawForbidArmGuard at h
    rw [if_pos h,if_pos hg']
    have helper (xs : List Bool) :
        (if xs[0]?.getD false = true then [false] else [true]) = [!xs.head?.getD false] := by
      cases xs with
      | nil => rfl
      | cons b rest => cases b <;> rfl
    exact helper _
  · have h := hg'
    unfold rawForbidArmGuard at h
    rw [if_neg h,if_neg hg']

theorem rawForbidLiteralArm_exact {k w t : Nat} (D : TMDesc)
    (d : Nat) (row : List Bool) (code : RawCircuit)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k → Γ)
    (wf : D.WF) (hwu : D.w ≤ w) (hd : d < 2^w)
    (hf : decodeTrialBits w (nativeTrialDecodeState D) row = some (.forbid t m a v)) :
    rawForbidLiteralArm w k code.encode (Nat.toBits w d)
      (leftPad w (nativeHaltLiteral D.w (encodeDesc D))) row =
      [forbidRawArm (k:=k) D w d t row m code] := by
  classical
  have hl : row.length = trialBitLength k w := by
    by_contra h
    simp [decodeTrialBits,h] at hf
  have hlen (i : Nat) (hi : i+w ≤ row.length) : (slotSlice row i w).length = w := by
    simp only [slotSlice,List.length_take,List.length_drop]; omega
  obtain ⟨ht,hs,_,_,_⟩ := forbidHeaderFields _ row t m a v hf
  have htime := hlen 2 (by unfold trialBitLength at hl; omega)
  have hstate := hlen (2+w) (by unfold trialBitLength at hl; omega)
  have hq := state_numeral_exact D _ _ hs
  have hclock : (¬ nativeBinaryLess (Nat.toBits w d) (slotSlice row 2 w)) ↔ t ≤ d := by
    rw [nativeBinaryLess_exact,htime,Nat.length_toBits,Nat.fromBits_toBits hd]
    change (¬ (w=w ∧ d < readNatField row 2 w)) ↔ _
    simp [← ht]
  have hhalt : D.toTM.qhalt.val = D.qhalt := by
    simp [TMDesc.toTM,Nat.min_eq_left wf.qhalt_lt.le]
  have hhold : (leftPad w (nativeHaltLiteral D.w (encodeDesc D))).length = w ∧
      Nat.fromBits (leftPad w (nativeHaltLiteral D.w (encodeDesc D))) = D.qhalt := by
    rw [nativeHaltLiteral_exact,leftPad_toBits _ (by simpa only [Nat.length_toBits] using hwu),
      Nat.fromBits_toBits wf.qhalt_lt,Nat.length_toBits,
      Nat.fromBits_toBits (wf.qhalt_lt.trans_le (Nat.pow_le_pow_right (by decide) hwu))]
    exact ⟨rfl,rfl⟩
  have hstateGuard : slotSlice row (2+w) w = leftPad w (nativeHaltLiteral D.w (encodeDesc D)) ↔
      m.state = D.toTM.qhalt := by
    have H : Nat.fromBits (slotSlice row (2+w) w) = m.state.val := hq
    constructor
    · intro eq
      apply Fin.ext
      rw [hhalt,← H,eq,hhold.2]
    · intro eq
      apply Nat.fromBits_inj_of_length_eq (hstate.trans hhold.1.symm)
      rw [H,eq,hhalt,hhold.2]
  obtain ⟨ha,hv⟩ := forbid_payload_original _ row t m a v hf
  have hdan : rawForbidDanger (initGuardPacket w k [] row) ↔
      dangerB (initialAddr (k:=k) w row) (fun i => closureOldAddressed w row (.inl i : Fin k ⊕ Bool)) = true := by
    rw [← ha,← hv]
    simpa only [rawForbidDanger,initGuardPacket,rawForbidWidth,rawForbidK,rawForbidRow,
      pairFst_pair,pairSnd_pair,List.length_replicate] using
      literalForbidDanger_iff_decoded (nativeTrialDecodeState D) row t m a v hf
  have hguard : rawForbidArmGuard w k (Nat.toBits w d) (leftPad w (nativeHaltLiteral D.w (encodeDesc D))) row ↔
      t ≤ d ∧ m.state = D.toTM.qhalt ∧ distinctB (initialAddr (k:=k) w row) = true ∧
      dangerB (initialAddr (k:=k) w row) (fun i => closureOldAddressed w row (.inl i : Fin k ⊕ Bool)) = true :=
    hclock.and (hstateGuard.and ((initGuard_exact w [] row hl).and hdan))
  unfold rawForbidLiteralArm forbidRawArm
  rw [propext hguard,
    initStrictHead_exact,forbidOmitWitnessExact D row m a v hl hf]
  dsimp only
  by_cases hg : t ≤ d ∧ m.state = D.toTM.qhalt ∧ distinctB (initialAddr (k:=k) w row) = true ∧
      dangerB (initialAddr (k:=k) w row) (fun i => closureOldAddressed w row (.inl i : Fin k ⊕ Bool)) = true
  · rw [if_pos hg,if_pos hg]
  · rw [if_neg hg,if_neg hg]

end PNPBlueprint.FixedAlternation.NativeSafety

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

/-- Same code, original paid phase field, whole original input, and original
paid trial width. All physical descriptor/header/suffix data are derived,
not new advice. -/
noncomputable def rawOriginalTrialDispatcher (w k : Nat)
    (code phase deadline x row : List Bool) : List Bool :=
  let desc := stepDescPrefix x
  let junk := stepDescSuffix x
  let u := rawStepPrefixWidth x
  @ite _ (rawInitTagOK w k row) (Classical.propDecidable _)
    (initGuardedFieldsCall w k code phase desc junk row)
    (@ite _ (rawStepTagOK w k u row) (Classical.propDecidable _)
      (stepOriginalFieldsCall w k u code desc deadline x row)
      (@ite _ (rawForbidTagOK w k u row) (Classical.propDecidable _)
        (rawForbidLiteralArm w k code deadline (leftPad w (nativeHaltLiteral u desc)) row) [true]))

theorem rawOriginalTrialDispatcher_mem_FP {W K : List Bool → Nat}
    {c p d x r : List Bool → List Bool} (hw : UnaryFn W) (hk : UnaryFn K)
    (hc : c ∈ FP) (hp : p ∈ FP) (hd : d ∈ FP) (hx : x ∈ FP) (hr : r ∈ FP) :
    (fun z => rawOriginalTrialDispatcher (W z) (K z) (c z) (p z) (d z) (x z) (r z)) ∈ FP := by
  classical
  have hpre := mem_FP_comp hx stepDescPrefix_mem_FP
  have hpost := mem_FP_comp hx stepDescSuffix_mem_FP
  have hu := rawStepPrefixWidth_unary hx
  have hhalt := leftPad_mem_FP hw (nativeHaltLiteral_mem_FP hu hpre)
  have hresult := (rawInitTagOK_FP hw hk hr).ite_mem_FP
    (initGuardedFieldsCall_mem_FP hw hk hc hp hpre hpost hr)
    ((rawStepTagOK_FP hw hk hu hr).ite_mem_FP
      (stepOriginalFieldsCall_mem_FP hw hk hu hc hpre hd hx hr)
      ((rawForbidTagOK_FP hw hk hu hr).ite_mem_FP
        (rawForbidLiteralArm_mem_FP hw hk hc hd hhalt hr) (constFn_mem_FP [true])))
  apply mem_FP_of_eq hresult
  intro z
  unfold rawOriginalTrialDispatcher
  dsimp only [Function.comp_apply]

theorem rawOriginalTrialDispatcher_exact (D : TMDesc) (w k d : Nat)
    (phase junk row : List Bool) (code : RawCircuit) (wf : D.WF) (hwu : D.w ≤ w)
    (hp : phase.length ≤ w) (hd : d < 2^w) :
    rawOriginalTrialDispatcher w k code.encode phase (Nat.toBits w d) (encodeDesc D ++ junk) row =
      [rawOneCodeCore k D (encodeDesc D) junk row w d (Nat.fromBits phase) code] := by
  classical
  unfold rawOriginalTrialDispatcher rawOneCodeCore
  dsimp only
  rw [(stepDescPrefixSuffix_exact D junk).1,(stepDescPrefixSuffix_exact D junk).2,
    rawStepPrefixWidth_exact D junk]
  cases htag : decodeTrialBits (k:=k) w (nativeTrialDecodeState D) row with
  | none =>
    obtain ⟨hi,hs,hf⟩ := (rawAllTagsAbsent_iff D w k row).mpr htag
    rw [if_neg hi,if_neg hs,if_neg hf]
  | some t =>
    cases t with
    | initial a =>
      have hi := (rawInitTagOK_exact D w k row).mpr ⟨a,htag⟩
      rw [if_pos hi]
      exact rawInitCallExact D w phase junk row code hp hi
    | closure t m a v =>
      have hi : ¬ rawInitTagOK w k row := by
        rw [rawInitTagOK_exact D,htag]; simp
      have hs := (rawStepTagOK_exact D w k row).mpr ⟨t,m,a,v,htag⟩
      rw [if_neg hi,if_pos hs]
      exact stepOriginalFieldsCall_exact D d (encodeDesc D ++ junk) row m a v code hwu wf hd htag
    | forbid t m a v =>
      have hi : ¬ rawInitTagOK w k row := by
        rw [rawInitTagOK_exact D,htag]; simp
      have hs : ¬ rawStepTagOK w k D.w row := by
        rw [rawStepTagOK_exact D,htag]; simp
      have hf := (rawForbidTagOK_exact D w k row).mpr ⟨t,m,a,v,htag⟩
      rw [if_neg hi,if_neg hs,if_pos hf]
      exact rawForbidLiteralArm_exact D d row code m a v wf hwu hd htag

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.forbidHeaderFields
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.forbidHeaderExact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.forbidOmitWitnessExact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawForbidLiteralArm_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawForbidLiteralArm_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawOriginalTrialDispatcher_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawOriginalTrialDispatcher_mem_FP
