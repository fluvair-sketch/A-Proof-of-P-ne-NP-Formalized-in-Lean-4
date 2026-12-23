import PNPBlueprint.SingleClockRawStepPrefixFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

def rawInitTagOK (w k : Nat) (row : List Bool) : Prop :=
  row.length = trialBitLength k w ∧ slotSlice row 0 2 = [false,false]

def rawForbidTagOK (w k u : Nat) (row : List Bool) : Prop :=
  row.length = trialBitLength k w ∧ slotSlice row 0 2 = [true,false] ∧ rawStepStateOK w u row

theorem rawTrialLen_unary {W K : List Bool → Nat} (hw : UnaryFn W) (hk : UnaryFn K) :
    UnaryFn (fun z => trialBitLength (K z) (W z)) :=
  (((UnaryFn.const 2).add ((UnaryFn.const 5).mul hw)).add
    (hk.mul (hw.add (UnaryFn.const 1)))).add ((UnaryFn.const 2).mul (hk.add (UnaryFn.const 2)))

theorem rawInitTagOK_FP {W K : List Bool → Nat} {row : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hr : row ∈ FP) :
    FPPred (fun z => rawInitTagOK (W z) (K z) (row z)) :=
  (FPPred.eq (UnaryFn.length hr) (rawTrialLen_unary hw hk)).and
    (nativeStepWordEq_FP (slotSlice_mem_FP hr (UnaryFn.const 0) (UnaryFn.const 2))
      (constFn_mem_FP [false,false]))

theorem rawForbidTagOK_FP {W K U : List Bool → Nat} {row : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hu : UnaryFn U) (hr : row ∈ FP) :
    FPPred (fun z => rawForbidTagOK (W z) (K z) (U z) (row z)) :=
  (FPPred.eq (UnaryFn.length hr) (rawTrialLen_unary hw hk)).and
    ((nativeStepWordEq_FP (slotSlice_mem_FP hr (UnaryFn.const 0) (UnaryFn.const 2))
      (constFn_mem_FP [true,false])).and (rawStepStateOK_FP hw hu hr))

private theorem rawTagWord (w k : Nat) (row word : List Bool)
    (hrow : row.length = trialBitLength k w) (hword : word.length = 2) :
    slotSlice row 0 2 = word ↔ readNatField row 0 2 = Nat.fromBits word := by
  change slotSlice row 0 2 = word ↔ Nat.fromBits (slotSlice row 0 2) = Nat.fromBits word
  have hlen : (slotSlice row 0 2).length = word.length := by
    simp [hword,slotSlice,List.length_take,Nat.min_eq_left (by unfold trialBitLength at hrow; omega : 2 ≤ row.length)]
  exact ⟨congrArg Nat.fromBits,Nat.fromBits_inj_of_length_eq hlen⟩

theorem rawInitTagOK_exact (D : TMDesc) (w k : Nat) (row : List Bool) :
    rawInitTagOK w k row ↔
      ∃ a, decodeTrialBits (k:=k) w (nativeTrialDecodeState D) row = some (.initial a) := by
  by_cases hl : row.length = trialBitLength k w
  · rw [rawInitTagOK,rawTagWord w k row _ hl rfl]
    simp only [hl,true_and,decodeTrialBits,ne_eq,not_true_eq_false,ite_false]
    change readNatField row 0 2 = 0 ↔ _
    split
    · rename_i he
      simp [he]
    · rename_i he
      cases e : nativeTrialDecodeState D (readNatField row (2+w) w) <;> simp [he,e,Option.bind]
    · rename_i he
      cases e : nativeTrialDecodeState D (readNatField row (2+w) w) <;> simp [he,e,Option.bind]
    · rename_i he0 he1 he2
      constructor
      · exact fun h => (he0 h).elim
      · rintro ⟨_,h⟩; contradiction
  · simp [rawInitTagOK,hl,decodeTrialBits]

theorem rawForbidTagOK_exact (D : TMDesc) (w k : Nat) (row : List Bool) :
    rawForbidTagOK w k D.w row ↔
      ∃ t m a v, decodeTrialBits (k:=k) w (nativeTrialDecodeState D) row = some (.forbid t m a v) := by
  by_cases hl : row.length = trialBitLength k w
  · have hle : 2+w+w ≤ row.length := by unfold trialBitLength at hl; omega
    rw [rawForbidTagOK,rawTagWord w k row _ hl rfl,rawStepStateOK_exact w D.w row hle]
    simp only [hl,true_and,decodeTrialBits,ne_eq,not_true_eq_false,ite_false]
    change (readNatField row 0 2 = 2 ∧ readNatField row (2+w) w < 2^D.w+1) ↔ _
    split
    · rename_i he
      simp [he]
    · rename_i he
      by_cases h : readNatField row (2+w) w < 2^D.w+1 <;> simp [he,nativeTrialDecodeState,h,Option.bind]
    · rename_i he
      by_cases h : readNatField row (2+w) w < 2^D.w+1 <;> simp [he,nativeTrialDecodeState,h,Option.bind]
    · rename_i he0 he1 he2
      constructor
      · rintro ⟨h,_⟩; exact (he2 h).elim
      · rintro ⟨t,m,a,v,h⟩; contradiction
  · simp [rawForbidTagOK,hl,decodeTrialBits]

theorem rawAllTagsAbsent_iff (D : TMDesc) (w k : Nat) (row : List Bool) :
    (¬ rawInitTagOK w k row ∧ ¬ rawStepTagOK w k D.w row ∧ ¬ rawForbidTagOK w k D.w row) ↔
      decodeTrialBits (k:=k) w (nativeTrialDecodeState D) row = none := by
  rw [rawInitTagOK_exact D,rawStepTagOK_exact D,rawForbidTagOK_exact D]
  cases h : decodeTrialBits (k:=k) w (nativeTrialDecodeState D) row with
  | none => simp
  | some x => cases x <;> simp

/-- No new phase field is generated here: this bridges the paid original
phase bits to the original raw INIT branch. Unlike the specialized compiler
theorem this does not specialize the store or circuit to any particular TM. -/
theorem rawInitCallExact {k : Nat} (D : TMDesc) (w : Nat)
    (phase junk row : List Bool) (code : RawCircuit) (hfit : phase.length ≤ w)
    (hinit : rawInitTagOK w k row) :
    initGuardedFieldsCall w k code.encode phase (encodeDesc D) junk row =
      [if distinctB (initialAddr (k:=k) w row) then
        (code.eval? (checkpointInitialPayload w k (Nat.fromBits phase) (encodeDesc D) junk row)).getD false
      else true] := by
  classical
  unfold initGuardedFieldsCall
  rw [propext (initGuard_exact w code.encode row hinit.1),initStrictHead_exact,
    initFPLiteral_exact _ _ phase _ _ _ hfit]
  split <;> simp_all

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawInitTagOK_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawInitTagOK_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawForbidTagOK_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawForbidTagOK_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawAllTagsAbsent_iff
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawInitCallExact
