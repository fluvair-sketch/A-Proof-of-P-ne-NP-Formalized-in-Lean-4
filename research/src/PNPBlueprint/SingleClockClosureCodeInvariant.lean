import PNPBlueprint.SingleClockClosureKeepLoop

/-! One code defines the typed invariant on its exact input packet.
Canonical spelling of old fields and original address payload discharges
both realization premises, without a truth-table agreement oracle. -/
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

def typedInvHeader (raw : TMDesc) (w t : Nat) (m : Meta raw.toTM.Q) : List Bool :=
  Nat.toBits w t ++ Nat.toBits w m.state.val ++ Nat.toBits w m.inputHead ++
    Nat.toBits w m.workHead ++ Nat.toBits w m.outHead

def invariantOfCode {k : Nat} (raw : TMDesc) (w : Nat) (code : RawCircuit) :
    BoolInv k raw.toTM.Q :=
  fun t m a v => (code.eval? (keepTypedQuery w (typedInvHeader raw w t m) a v)).getD false

theorem closure_row_length {k : Nat} (raw : TMDesc) (w t : Nat) (row : List Bool)
    (m : Meta raw.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (h : decodeTrialBits w (nativeTrialDecodeState raw) row = some (.closure t m a v)) :
    row.length = trialBitLength k w := by
  unfold decodeTrialBits at h
  by_contra hn
  simp [hn] at h

theorem field_eq_bits (row : List Bool) (p w : Nat) (h : p+w ≤ row.length) :
    Nat.toBits w (readNatField row p w) = (row.drop p).take w := by
  have hl : ((row.drop p).take w).length = w := by
    simp [List.length_take,List.length_drop,Nat.min_eq_left (by omega : w ≤ row.length-p)]
  unfold readNatField
  simpa only [hl] using Nat.toBits_fromBits ((row.drop p).take w)

theorem state_numeral_exact (raw : TMDesc) (i : Nat) (q : raw.toTM.Q)
    (h : nativeTrialDecodeState raw i = some q) : i = q.val := by
  unfold nativeTrialDecodeState at h
  split at h
  · exact congrArg Fin.val (Option.some.inj h)
  · contradiction

theorem old_typed_header {k : Nat} (raw : TMDesc) (w t : Nat) (row : List Bool)
    (m : Meta raw.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (h : decodeTrialBits w (nativeTrialDecodeState raw) row = some (.closure t m a v)) :
    keepKnownHeader w row = typedInvHeader raw w t m := by
  have hl := closure_row_length raw w t row m a v h
  unfold trialBitLength at hl
  obtain ⟨ht,hs,hi,hw,ho,_,_⟩ := closure_decoded_original_fields _ row t m a v h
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

private theorem flatten_slices {A : Type} (row : List A) (w n : Nat) :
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

theorem decoded_addr_slice {k : Nat} (w : Nat) (row : List Bool) (i : Fin k)
    (lengthEnough : 2+5*w+k*(w+1) ≤ row.length) :
    keepAddressBits w (initialAddr (k:=k) w row i) =
      ((row.drop (2+5*w+i.val*(w+1))).take (w+1)) := by
  let p := 2+5*w+i.val*(w+1)
  have d := Nat.mul_le_mul_right (w+1) (Nat.succ_le_of_lt i.isLt)
  have hp : p+w+1 ≤ row.length := by
    dsimp only [p]
    rw [Nat.succ_mul] at d
    omega
  have j : p < row.length := by omega
  change keepAddressBits w (if row[p]?.getD false then .out (readNatField row (p+1) w)
      else .work (readNatField row (p+1) w)) = _
  rw [List.getElem?_eq_getElem j]
  change keepAddressBits w (if row[p] then .out (readNatField row (p+1) w)
      else .work (readNatField row (p+1) w)) = ((row.drop p).take (w+1))
  rw [List.drop_eq_getElem_cons j,List.take_succ_cons]
  cases h : row[p] <;> simp [keepAddressBits,h,field_eq_bits row (p+1) w (by omega)]

theorem copied_addr_encoding {k : Nat} (raw : TMDesc) (w t : Nat) (row : List Bool)
    (m : Meta raw.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (h : decodeTrialBits w (nativeTrialDecodeState raw) row = some (.closure t m a v)) :
    ((row.drop (2+5*w)).take (k*(w+1))) =
      (List.ofFn fun i : Fin k => keepAddressBits w (a i)).flatten := by
  have hl := closure_row_length raw w t row m a v h
  unfold trialBitLength at hl
  obtain ⟨_,_,_,_,_,ha,_⟩ := closure_decoded_original_fields _ row t m a v h
  rw [ha,flatten_slices]
  simp only [List.drop_drop, decoded_addr_slice w row _ (by omega :
    2+5*w+k*(w+1) ≤ row.length)]

theorem closure_code_exact {k : Nat} (raw : TMDesc)
    (init : Cfg 1 raw.toTM.Q) (input row : List Bool) (w d t : Nat)
    (m : Meta raw.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (code : RawCircuit)
    (hinput : init.input.cells = (Tape.init (input.map Γ.ofBool)).cells)
    (hdec : decodeTrialBits w (nativeTrialDecodeState raw) row = some (.closure t m a v)) :
    closureGuardedRawCircuit (k:=k) raw input row w d t m code =
      testTrialBits raw.toTM init d w (nativeTrialDecodeState raw) (invariantOfCode (k:=k) raw w code) row := by
  apply closureGuardedRaw_exact raw init input row w d t m a v _ code hinput hdec
  · intro a' v' _
    rw [old_typed_header raw w t row m a v hdec]
    rfl
  · dsimp only
    unfold invariantOfCode keepTypedQuery typedInvHeader closureSuccessorPayload
    rw [copied_addr_encoding raw w t row m a v hdec]
    try simp only [List.append_assoc]

#print axioms old_typed_header
#print axioms copied_addr_encoding
#print axioms closure_code_exact
end PNPBlueprint.FixedAlternation.NativeSafety
