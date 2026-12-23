import PNPBlueprint.SingleClockNativeInitLiteralFP
import PNPBlueprint.SingleClockNativeOneCodeChecker
import PNPBlueprint.SingleClockForbiddenDistinctFP
import Complexitylib.Circuits.Encoding.Internal.Codec

/-! Exact FP initialization arm on canonical outer fields. The original
kept-address test is shared with FORBID only as a bit-level comparison;
INIT still reads its actual phase checkpoint instead of old raw values. -/
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

def initGuardPacket (w k : Nat) (code row : List Bool) : List Bool :=
  pair (pair (List.replicate w true) (List.replicate k true)) (pair code row)

noncomputable def initGuardedFieldsCall (w k : Nat)
    (code stateBits desc junk row : List Bool) : List Bool :=
  @ite _ (rawForbidDistinct (initGuardPacket w k code row)) (Classical.propDecidable _)
    [(strictCircuitResult (pair code (initFPLiteral w k stateBits desc junk row))).head?.getD false]
    [true]

theorem initGuardedFieldsCall_mem_FP
    {W K : List Bool → Nat} {c st desc junk row : List Bool → List Bool}
    (hW : UnaryFn W) (hK : UnaryFn K) (hc : c ∈ FP) (hs : st ∈ FP)
    (hd : desc ∈ FP) (hj : junk ∈ FP) (hr : row ∈ FP) :
    (fun z => initGuardedFieldsCall (W z) (K z) (c z) (st z) (desc z) (junk z) (row z)) ∈ FP := by
  classical
  have hpack : (fun z => initGuardPacket (W z) (K z) (c z) (row z)) ∈ FP :=
    Cobham.pairFn_mem_FP (Cobham.pairFn_mem_FP hW.mem_FP hK.mem_FP) (Cobham.pairFn_mem_FP hc hr)
  have he := mem_FP_comp
    (Cobham.pairFn_mem_FP hc (initFPLiteral_mem_FP hW hK hs hd hj hr))
    strictCircuitResult_mem_FP
  exact (rawForbidDistinct_FP.comp hpack).ite_mem_FP
    (mem_FP_of_eq (getBit_mem_FP he (UnaryFn.const 0)) (fun z => by
      dsimp only [Function.comp_apply]
      cases strictCircuitResult (pair (c z) (initFPLiteral (W z) (K z) (st z) (desc z) (junk z) (row z))) <;> rfl))
    (constFn_mem_FP [true])

theorem initStrictHead_exact (code : RawCircuit) (x : List Bool) :
    (strictCircuitResult (pair code.encode x)).head?.getD false = (code.eval? x).getD false := by
  cases h : code.eval? x with
  | some b => rw [strictCircuitResult_complete _ _ _ h]; rfl
  | none =>
    have hz : strictCircuitResult (pair code.encode x) = [] := by
      rcases (show strictCircuitResult (pair code.encode x) = [] ∨
        ∃ b, strictCircuitResult (pair code.encode x) = [b] from by
          unfold strictCircuitResult checkedCircuitInnerResult
          split <;> (try split) <;> simp) with h0 | ⟨b,hb⟩
      · exact h0
      · obtain ⟨c,y,he,hv⟩ := strictCircuitResult_sound _ _ hb
        have hx := congrArg pairSnd he
        have hc := congrArg pairFst he
        simp only [pairSnd_pair] at hx
        simp only [pairFst_pair] at hc
        have ee : code=c := by
          have z := congrArg RawCircuit.decode? hc
          simpa only [RawCircuit.decode?_encode,Option.some.injEq] using z
        subst c
        subst y
        rw [h] at hv
        contradiction
    rw [hz]
    rfl

theorem initGuard_exact {k : Nat} (w : Nat) (code row : List Bool)
    (hlen : row.length = trialBitLength k w) :
    rawForbidDistinct (initGuardPacket w k code row) ↔
      distinctB (initialAddr (k:=k) w row) = true := by
  rw [distinctB_correct]
  have same (i j : Fin k) : literalAddressSame w i.val j.val row ↔
      initialAddr w row i = initialAddr (k:=k) w row j := by
    have hlenOf (q : Fin k) : (literalAddressBits w q.val row).length = w := by
      have hM : (q.val+1)*(w+1) ≤ k*(w+1) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hM
      simp only [literalAddressBits,forbidAddrOffset,List.length_take,List.length_drop,
        hlen,trialBitLength]
      omega
    have heq : Nat.fromBits (literalAddressBits w i.val row) =
        Nat.fromBits (literalAddressBits w j.val row) ↔
        literalAddressBits w i.val row = literalAddressBits w j.val row :=
      ⟨Nat.fromBits_inj_of_length_eq ((hlenOf i).trans (hlenOf j).symm), congrArg Nat.fromBits⟩
    unfold literalAddressSame
    change (_ = _ ∧ literalAddressBits w i.val row = literalAddressBits w j.val row) ↔
      (if row[forbidAddrOffset w i.val]?.getD false then Writable.out (Nat.fromBits (literalAddressBits w i.val row))
       else Writable.work (Nat.fromBits (literalAddressBits w i.val row))) =
      (if row[forbidAddrOffset w j.val]?.getD false then Writable.out (Nat.fromBits (literalAddressBits w j.val row))
       else Writable.work (Nat.fromBits (literalAddressBits w j.val row)))
    cases hi : row[forbidAddrOffset w i.val]?.getD false <;>
      cases hj : row[forbidAddrOffset w j.val]?.getD false <;> simp [hi,hj,heq]
  simp only [rawForbidDistinct,initGuardPacket,rawForbidK,rawForbidWidth,rawForbidRow,
    pairFst_pair,pairSnd_pair,List.length_replicate]
  constructor
  · intro h i j he
    rcases h i.val i.isLt j.val j.isLt with heq|bad
    · exact Fin.ext heq
    · exact False.elim (bad ((same i j).mpr he))
  · intro h i hi j hj
    by_cases he : i=j
    · exact Or.inl he
    · exact Or.inr (fun e => he (congrArg Fin.val (h ((same ⟨i,hi⟩ ⟨j,hj⟩).mp e))))

/-- Full INIT physical check on the true compiler checkpoint. Same code,
same original guards and bits, and absent result means false. -/
theorem initGuardedFieldsCall_native {j k : Nat} (D : TM j)
    (junk row phase : List Bool) (B d : Nat) (code : RawCircuit) (a : Fin k → Writable)
    (phaseValue : Nat.fromBits phase = (rawCompilerCheckpoint D []).state.val)
    (phaseFit : phase.length ≤ nativeTrialWidth (nativePackedCompilerTM D).descOfTM B d)
    (hdec : decodeTrialBits (nativeTrialWidth (nativePackedCompilerTM D).descOfTM B d)
       (nativeTrialDecodeState (nativePackedCompilerTM D).descOfTM) row = some (.initial a)) :
    let raw := (nativePackedCompilerTM D).descOfTM
    let w := nativeTrialWidth raw B d
    initGuardedFieldsCall w k code.encode phase (encodeDesc raw) junk row =
      [testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w
        (nativeTrialDecodeState raw) (invariantOfCode (k:=k) raw w code) row] := by
  classical
  dsimp only
  have hlen : row.length = trialBitLength k (nativeTrialWidth (nativePackedCompilerTM D).descOfTM B d) := by
    by_contra hn
    simp [decodeTrialBits,hn] at hdec
  unfold initGuardedFieldsCall
  rw [propext (initGuard_exact _ code.encode row hlen),initStrictHead_exact,
    initFPLiteral_exact _ _ phase _ _ _ phaseFit,phaseValue,init_literal_same_code D junk row B d a hdec]
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ hdec]
  simp only [testTrial, invariantOfCode,decoded_initial_addr _ row a hdec]
  split <;> rfl

#print axioms initGuardedFieldsCall_mem_FP
#print axioms initGuardedFieldsCall_native
end PNPBlueprint.FixedAlternation.NativeSafety