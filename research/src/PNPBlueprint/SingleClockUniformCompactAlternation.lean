import PNPBlueprint.SingleClockUniformShortClockFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

/-- This is a literal outer format check, not a compiler-image recognizer.
Malformed framing, zero-padded/nonpositive length words, and a length
shorter than the supplied nonempty physically delimited prefix are rejected. -/
def uniformCompactDomain (packet : List Bool) : Prop :=
  canonicalCircuitPair packet ∧
  (0 < (pairFst packet).length) ∧
  stepDescPrefix (pairFst packet) = pairFst packet ∧
  ((pairSnd packet).reverse)[0]?.getD false = true ∧
  binaryWordLE (pairFst packet).length.bits.reverse (pairSnd packet).reverse

theorem uniformCompactDomain_FP : FPPred uniformCompactDomain := by
  let hx := pairFst_mem_FP
  let hl := UnaryFn.length hx
  let hb := mem_FP_comp (bits_mem_FP hl) reverse_mem_FP
  let hn := mem_FP_comp pairSnd_mem_FP reverse_mem_FP
  exact canonicalCircuitPair_FP.and ((FPPred.lt (UnaryFn.const 0) hl).and
    ((nativeStepWordEq_FP (mem_FP_comp hx stepDescPrefix_mem_FP) hx).and
      ((FPPred.getBit hn (UnaryFn.const 0)).and (binaryWordLE_FP hb hn))))

def uniformCompactRowLength (k : Nat) (p : List Bool) : Nat :=
  let desc := pairFst p
  let total := pairSnd p
  trialBitLength k (uniformShortClockWidth (rawStepPrefixWidth desc) k desc total)

theorem uniformCompactRowLength_unary (k : Nat) : UnaryFn (uniformCompactRowLength k) :=
  rawTrialLen_unary
    (uniformShortClockWidth_unary (rawStepPrefixWidth_unary pairFst_mem_FP) (UnaryFn.const k)
      pairFst_mem_FP pairSnd_mem_FP) (UnaryFn.const k)

theorem uniformCompactRowLength_poly (k : Nat) :
    ∃ q : Polynomial Nat, ∀ x, uniformCompactRowLength k x ≤ q.eval x.length := by
  obtain ⟨tapes,M,q,h⟩ := mem_FP_iff_computesInTime_polynomial.mp
    (uniformCompactRowLength_unary k).mem_FP
  exact ⟨q,fun x => by simpa only [List.length_replicate] using h.output_length_le x⟩

theorem uniformCompactWorker_bad_row (phaseReader : List Bool → List Bool) (k : Nat)
    (packet code row : List Bool) (h : row.length ≠ uniformCompactRowLength k packet) :
    uniformCompactWorker phaseReader k (pair (pair packet code) row) = [true] := by
  unfold uniformCompactRowLength at h
  unfold uniformCompactWorker virtualTrialDispatcher
  simp only [pairFst_pair,pairSnd_pair,rawInitTagOK,rawForbidTagOK,rawStepTagOK,h,false_and,ite_false]

private theorem uniformCompactWorker_singleton (phaseReader : List Bool → List Bool)
    (k : Nat) (z : List Bool) : ∃ b : Bool, uniformCompactWorker phaseReader k z = [b] := by
  classical
  unfold uniformCompactWorker virtualTrialDispatcher
  dsimp only
  split
  · unfold virtualInitArm
    split <;> exact ⟨_,rfl⟩
  · split
    · unfold virtualStepArm
      split <;> exact ⟨_,rfl⟩
    · split
      · unfold rawForbidLiteralArm
        split <;> exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩

def uniformCompactPBody (phaseReader : List Bool → List Bool) (k : Nat) : Language :=
  {z | uniformCompactDomain (pairFst (pairFst z)) ∧
    (uniformCompactWorker phaseReader k z).head?.getD false = true}

theorem uniformCompactPBody_P {phaseReader : List Bool → List Bool}
    (hp : phaseReader ∈ FP) (k : Nat) :
    uniformCompactPBody phaseReader k ∈ P := by
  have hD := uniformCompactDomain_FP.comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  have hM := (FPPred.getBit (uniformCompactWorker_mem_FP hp k) (UnaryFn.const 0)).of_iff (fun z => by
    change (uniformCompactWorker phaseReader k z)[0]?.getD false = true ↔
      (uniformCompactWorker phaseReader k z).head?.getD false = true
    cases uniformCompactWorker phaseReader k z <;> rfl)
  exact (hD.and hM).mem_P

def uniformCompactLanguage (phaseReader : List Bool → List Bool) (k : Nat)
    (budget : Polynomial Nat) : Language :=
  {packet | uniformCompactDomain packet ∧ ∃ code : List Bool, code.length ≤ budget.eval packet.length ∧
    ∀ row : List Bool, row.length = uniformCompactRowLength k packet →
      uniformCompactWorker phaseReader k (pair (pair packet code) row) = [true]}

theorem uniformCompactLanguage_SigmaP_two {phaseReader : List Bool → List Bool}
    (hp : phaseReader ∈ FP) (k : Nat) (budget : Polynomial Nat) :
    uniformCompactLanguage phaseReader k budget ∈ SigmaP 2 := by
  obtain ⟨q,hq⟩ := uniformCompactRowLength_poly k
  rw [show (2 : Nat) = 1+1 from rfl,SigmaP_succ,PiP_one]
  refine ⟨budget,polyForallLang q (uniformCompactPBody phaseReader k),
    ⟨q,uniformCompactPBody phaseReader k,uniformCompactPBody_P hp k,rfl⟩,?_⟩
  ext packet
  change (uniformCompactDomain packet ∧ ∃ code : List Bool, code.length ≤ budget.eval packet.length ∧ _) ↔ _
  simp only [mem_polyExistsLang,mem_polyForallLang,uniformCompactPBody,Set.mem_setOf_eq,pairFst_pair]
  constructor
  · rintro ⟨dom,code,hc,hu⟩
    refine ⟨code,hc,fun row _ => ⟨dom,?_⟩⟩
    by_cases hL : row.length = uniformCompactRowLength k packet
    · rw [hu row hL]; rfl
    · rw [uniformCompactWorker_bad_row phaseReader k packet code row hL]; rfl
  · rintro ⟨code,hc,hu⟩
    refine ⟨(hu [] (Nat.zero_le _)).1,code,hc,fun row hL => ?_⟩
    have hle : row.length ≤ q.eval (pair packet code).length := by
      rw [hL]
      exact (hq packet).trans (polynomial_eval_mono_nat q (by rw [pair_length]; omega))
    have hb := (hu row hle).2
    obtain ⟨b,hb'⟩ := uniformCompactWorker_singleton phaseReader k (pair (pair packet code) row)
    rw [hb'] at hb
    exact hb'.trans (congrArg (fun x : Bool => [x]) hb)

private theorem uniformPacketBits_last (n : Nat) (hn : n ≠ 0) :
    (n.bits.reverse)[0]?.getD false = true := by
  induction n using Nat.binaryRec' with
  | zero => contradiction
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h,List.reverse_cons]
    by_cases h0 : n=0
    · subst n
      rw [Nat.zero_bits,List.reverse_nil,List.nil_append]
      exact h rfl
    · have hlen : 0 < n.bits.reverse.length := by
        by_contra H
        have eql : n.bits = [] := by
          have H' : n.bits.length = 0 := by
            rw [List.length_reverse] at H; omega
          exact List.length_eq_zero_iff.mp H'
        have e := Nat.fromBitsLE_bits n
        rw [eql] at e
        exact h0 e.symm
      rw [List.getElem?_append_left hlen]
      exact ih h0

theorem uniformCompactDomain_encoded (d : TMDesc) (pad : Nat) :
    uniformCompactDomain (pair (encodeDesc d) (encodeDesc d ++ List.replicate pad false).length.bits) := by
  let desc := encodeDesc d
  let n := (desc ++ List.replicate pad false).length
  change uniformCompactDomain (pair desc n.bits)
  have hlen : 0 < desc.length := by
    unfold desc encodeDesc TMDesc.syms
    simp only [List.flatMap_append,List.length_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,Γw.length_encode]
    omega
  have hD : desc.length ≤ n := by simp [n]
  have hs : stepDescPrefix desc = desc := by
    have H := (stepDescPrefixSuffix_exact d []).1
    rw [List.append_nil] at H
    exact H
  unfold uniformCompactDomain canonicalCircuitPair
  simp only [pairFst_pair,pairSnd_pair]
  refine ⟨by trivial,hlen,hs,uniformPacketBits_last n (by omega),?_⟩
  rw [binaryWordLE_exact]
  change Nat.fromBitsLE desc.length.bits ≤ Nat.fromBitsLE n.bits
  simpa only [Nat.fromBitsLE_bits] using hD

theorem uniformCompactDomain_own {j : Nat} (D : TM j) (pad : Nat) :
    uniformCompactDomain (selfPacket (nativePackedCompilerTM D) pad) :=
  uniformCompactDomain_encoded (nativePackedCompilerTM D).descOfTM pad

/-- Non-vacuous examples of real rejection despite the neutral invalid-row
default: missing framing and positive-integer length violations. -/
theorem uniformCompactLanguage_rejects_empty (phaseReader : List Bool → List Bool)
    (k : Nat) (budget : Polynomial Nat) :
    [] ∉ uniformCompactLanguage phaseReader k budget := by
  rintro ⟨h,_⟩
  rcases h with ⟨_,ha,_⟩
  exact (Nat.lt_irrefl 0) ha

theorem uniformCompactLanguage_rejects_missing_length (phaseReader : List Bool → List Bool)
    (k : Nat) (budget : Polynomial Nat) (desc : List Bool) :
    pair desc [] ∉ uniformCompactLanguage phaseReader k budget := by
  rintro ⟨h,_⟩
  rcases h with ⟨_,_,_,hm,_⟩
  simp [pairSnd_pair] at hm

private theorem prefixWidth_le_len (d : List Bool) : rawStepPrefixWidth d ≤ d.length := by
  unfold rawStepPrefixWidth
  rw [length_findFirst]
  calc
    _ ≤ ∑ _ ∈ Finset.range d.length, (1 : Nat) :=
      Finset.sum_le_sum (fun i hi => by split <;> omega)
    _ = _ := by simp

theorem uniformCompactWidth_linear (k : Nat) (desc total : List Bool) :
    uniformShortClockWidth (rawStepPrefixWidth desc) k desc total ≤
      2*(pair desc total).length+k+3 := by
  let L := (pair desc total).length
  have hd : desc.length ≤ L := by unfold L; rw [pair_length]; omega
  have ht : total.length ≤ L := by unfold L; rw [pair_length]; omega
  have hu := prefixWidth_le_len desc
  have B : compactPacketRadius k desc total ≤ L+k+1 := by
    unfold compactPacketRadius
    apply max_le
    · omega
    · apply max_le
      · omega
      · apply max_le <;> (change _ ≤ L+k+1; omega)
  unfold uniformShortClockWidth uniformShortClockExp
  change max (rawStepPrefixWidth desc+1) (compactPacketRadius k desc total+L+1+1) ≤ 2*L+k+3
  apply max_le <;> omega

theorem uniformCompact_canonical_row_linear (k : Nat) (desc total : List Bool) :
    uniformCompactRowLength k (pair desc total) ≤
      trialBitLength k (2*(pair desc total).length+k+3) := by
  unfold uniformCompactRowLength
  simp only [pairFst_pair,pairSnd_pair]
  unfold trialBitLength
  gcongr
  all_goals exact uniformCompactWidth_linear k desc total

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactLanguage_SigmaP_two
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactLanguage_rejects_empty
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactLanguage_rejects_missing_length
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactWidth_linear
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.uniformCompact_canonical_row_linear
