import PNPBlueprint.SingleClockClosureCodeInvariant

/-! One raw native checker on the actual original compiler checkpoint:
all three tags consume one retained raw circuit, no assumed realization
or always-output oracle. Runtime compilation is a different obligation. -/
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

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


theorem init_literal_same_code {j k : Nat} (D : TM j) (junk row : List Bool)
    (B d : Nat) (a : Fin k → Writable)
    (hdec : decodeTrialBits (nativeTrialWidth (nativePackedCompilerTM D).descOfTM B d)
      (nativeTrialDecodeState (nativePackedCompilerTM D).descOfTM) row = some (.initial a)) :
    let raw := (nativePackedCompilerTM D).descOfTM
    let w := nativeTrialWidth raw B d
    checkpointInitialPayload w k (rawCompilerCheckpoint D []).state.val (encodeDesc raw) junk row =
      keepTypedQuery w (typedInvHeader raw w 0 (viewMeta (rawCompilerCheckpoint D junk))) a
        (fun i => viewCell (rawCompilerCheckpoint D junk) (a i)) := by
  dsimp only
  let raw := (nativePackedCompilerTM D).descOfTM
  let w := nativeTrialWidth raw B d
  have hl : row.length = trialBitLength k w := by
    change decodeTrialBits w (nativeTrialDecodeState raw) row = some (.initial a) at hdec
    unfold decodeTrialBits at hdec
    by_contra hn
    simp [hn] at hdec
  have ha := decoded_initial_addr _ row a hdec
  have hb : 2+5*w+k*(w+1) ≤ row.length := by unfold trialBitLength at hl; omega
  have hf : ((row.drop (2+5*w)).take (k*(w+1))) =
      (List.ofFn fun i : Fin k => keepAddressBits w (initialAddr w row i)).flatten := by
    rw [initial_flatten_slices]
    simp only [List.drop_drop,decoded_addr_slice w row _ hb]
  have hV (i : Fin k) : checkpointWritable (encodeDesc (nativePackedCompilerTM D).descOfTM) junk a i =
      viewCell (rawCompilerCheckpoint D junk) (a i) :=
    checkpointWritable_exact D junk a i
  have hs : (viewMeta (rawCompilerCheckpoint D junk)).state.val =
      (rawCompilerCheckpoint D []).state.val :=
    congrArg Fin.val (rawCompiler_checkpoint_state D junk)
  obtain ⟨hi,_,hw,ho⟩ := rawCompiler_checkpoint_heads D junk
  unfold checkpointInitialPayload keepTypedQuery typedInvHeader
  dsimp only
  simp only [viewMeta] at hs hi hw ho ⊢
  rw [hs,hi,hw,ho,hf,←ha]
  simp only [hV,List.append_assoc] <;> rfl

theorem forbid_payload_original {k w : Nat} {Q : Type}
    (state : Nat → Option Q) (row : List Bool) (t : Nat)
    (m : Meta Q) (a : Fin k → Writable) (v : Fin k → Γ)
    (hr : decodeTrialBits w state row = some (.forbid t m a v)) :
    a = initialAddr w row ∧ v = fun i => closureOldAddressed w row (.inl i : Fin k ⊕ Bool) := by
  unfold decodeTrialBits at hr
  split at hr
  · simp at hr
  · dsimp only at hr
    split at hr
    all_goals try simp at hr
    all_goals
      cases hs : state (readNatField row (2+w) w) <;>
        simp [hs,Bind.bind,Option.bind] at hr
    rcases hr with ⟨_,_,ha,hv⟩
    refine ⟨ha.symm,?_⟩
    rw [←hv]
    funext i
    unfold closureOldAddressed closureOldSymbol
    cases (readNatField row (2+5*w+k*(w+1)+2*rowIndex (.inl i : Fin k ⊕ Bool)) 2) with
    | zero => rfl
    | succ p => cases p with
      | zero => rfl
      | succ q => cases q <;> rfl

def forbidRawArm {k : Nat} (raw : TMDesc) (w d t : Nat) (row : List Bool)
    (m : Meta raw.toTM.Q) (code : RawCircuit) : Bool :=
  let a := initialAddr (k:=k) w row
  let v := fun i : Fin k => closureOldAddressed w row (.inl i : Fin k ⊕ Bool)
  if t≤d ∧ m.state=raw.toTM.qhalt ∧ distinctB a ∧ dangerB a v
  then !(code.eval? (keepTypedQuery w (typedInvHeader raw w t m) a v)).getD false
  else true

noncomputable def nativeOneCodeChecker {j : Nat} (k : Nat) (D : TM j)
    (junk row : List Bool) (B d : Nat) (code : RawCircuit) : Bool :=
  let raw := (nativePackedCompilerTM D).descOfTM
  let desc := encodeDesc raw
  let w := nativeTrialWidth raw B d
  match decodeTrialBits (k:=k) w (nativeTrialDecodeState raw) row with
  | none => true
  | some (.initial _) =>
    if distinctB (initialAddr (k:=k) w row) then
      (code.eval? (checkpointInitialPayload w k (rawCompilerCheckpoint D []).state.val desc junk row)).getD false
    else true
  | some (.closure t m _ _) => closureGuardedRawCircuit (k:=k) raw (desc++junk) row w d t m code
  | some (.forbid t m _ _) => forbidRawArm (k:=k) raw w d t row m code

/-- Total original raw-tag dispatcher, including malformed rows and
missing circuit results. All successful calls use canonical packets for
that same code, so no old/new invariant agreement oracle is supplied. -/
theorem nativeOneCodeChecker_exact {j : Nat} (k : Nat) (D : TM j)
    (junk row : List Bool) (B d : Nat) (code : RawCircuit) :
    let raw := (nativePackedCompilerTM D).descOfTM
    let w := nativeTrialWidth raw B d
    nativeOneCodeChecker k D junk row B d code =
      testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w (nativeTrialDecodeState raw)
        (invariantOfCode (k:=k) raw w code) row := by
  dsimp only
  let raw := (nativePackedCompilerTM D).descOfTM
  let w := nativeTrialWidth raw B d
  unfold nativeOneCodeChecker
  dsimp only
  change (match decodeTrialBits (k:=k) w (nativeTrialDecodeState raw) row with
    | none => true
    | some (.initial _) =>
      if distinctB (initialAddr (k:=k) w row) then
        (code.eval? (checkpointInitialPayload w k (rawCompilerCheckpoint D []).state.val (encodeDesc raw) junk row)).getD false
      else true
    | some (.closure t m _ _) =>
      closureGuardedRawCircuit (k:=k) raw (encodeDesc raw ++ junk) row w d t m code
    | some (.forbid t m _ _) => forbidRawArm (k:=k) raw w d t row m code) =
      testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w (nativeTrialDecodeState raw)
        (invariantOfCode (k:=k) raw w code) row
  cases hr : decodeTrialBits (k:=k) w (nativeTrialDecodeState raw) row with
  | none => simp only [testTrialBits,hr]
  | some tag =>
    rw [testTrialBits_valid _ _ _ _ _ _ _ _ hr]
    cases tag with
    | initial a =>
      rw [init_literal_same_code D junk row B d a hr]
      have ha := decoded_initial_addr _ row a hr
      simp only [testTrial, invariantOfCode,ha]
      rfl
    | closure t m a v =>
      exact closure_code_exact raw (rawCompilerCheckpoint D junk) _ row w d t m a v code rfl hr |>.trans
        (testTrialBits_valid _ _ _ _ _ _ _ _ hr)
    | forbid t m a v =>
      obtain ⟨ha,hv⟩ := forbid_payload_original _ row t m a v hr
      simp only [forbidRawArm,testTrial,invariantOfCode,ha,hv]

#print axioms init_literal_same_code
#print axioms forbid_payload_original
#print axioms nativeOneCodeChecker_exact
end PNPBlueprint.FixedAlternation.NativeSafety