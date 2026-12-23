import PNPBlueprint.SingleClockVirtualOwnArmsFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham Complexity.NTM.SingleTape

noncomputable def virtualTrialDispatcher (w k u : Nat)
    (code phase deadline desc total row : List Bool) : List Bool :=
  @ite _ (rawInitTagOK w k row) (Classical.propDecidable _)
    (virtualInitArm w k code phase desc total row)
    (@ite _ (rawStepTagOK w k u row) (Classical.propDecidable _)
      (virtualStepArm w k u code desc total deadline row)
      (@ite _ (rawForbidTagOK w k u row) (Classical.propDecidable _)
        (rawForbidLiteralArm w k code deadline (leftPad w (nativeHaltLiteral u desc)) row) [true]))

theorem virtualTrialDispatcher_mem_FP {W K U : List Bool → Nat}
    {c p d desc n r : List Bool → List Bool} (hw : UnaryFn W) (hk : UnaryFn K) (hu : UnaryFn U)
    (hc : c ∈ FP) (hp : p ∈ FP) (hd : d ∈ FP) (hx : desc ∈ FP) (hn : n ∈ FP) (hr : r ∈ FP) :
    (fun z => virtualTrialDispatcher (W z) (K z) (U z)
      (c z) (p z) (d z) (desc z) (n z) (r z)) ∈ FP := by
  classical
  have hhalt := leftPad_mem_FP hw (nativeHaltLiteral_mem_FP hu hx)
  exact (rawInitTagOK_FP hw hk hr).ite_mem_FP
    (virtualInitArm_mem_FP hw hk hc hp hx hn hr)
    ((rawStepTagOK_FP hw hk hu hr).ite_mem_FP
      (virtualStepArm_mem_FP hw hk hu hc hx hn hd hr)
      ((rawForbidTagOK_FP hw hk hu hr).ite_mem_FP
        (rawForbidLiteralArm_mem_FP hw hk hc hd hhalt hr) (constFn_mem_FP [true])))

theorem virtualTrialDispatcher_exact (D : TMDesc) (w k pad : Nat)
    (code phase deadline row : List Bool) :
    let x := encodeDesc D ++ List.replicate pad false
    virtualTrialDispatcher w k D.w code phase deadline (encodeDesc D) x.length.bits row =
      rawOriginalTrialDispatcher w k code phase deadline x row := by
  dsimp only
  unfold virtualTrialDispatcher rawOriginalTrialDispatcher
  dsimp only
  rw [(stepDescPrefixSuffix_exact D _).1,(stepDescPrefixSuffix_exact D _).2,
    rawStepPrefixWidth_exact D _,virtualInitArm_exact,virtualStepArm_exact]

/-- Canonical total-length representation on a genuine short packet.
Numerical values of packet lengths are never taken from totalLE by unary
expansion; only its bit count is used in these original clock fields. -/
def compactPacketRadius (k : Nat) (desc totalLE : List Bool) : Nat :=
  max k (max (desc.length+1) (max (totalLE.length+1) ((pair desc totalLE).length+1)))

def compactPacketDeadline (j : Nat) (p : Polynomial Nat) (desc totalLE : List Bool) : Nat :=
  1 + nativePackedTailCost totalLE.length (pair desc totalLE).length j (p.eval (pair desc totalLE).length)

def compactPacketWidth (u j k : Nat) (p : Polynomial Nat) (desc totalLE : List Bool) : Nat :=
  max (u+1) (compactPacketRadius k desc totalLE+compactPacketDeadline j p desc totalLE).size

private theorem compactEval_unary (p : Polynomial Nat) {F : List Bool → Nat} (hF : UnaryFn F) :
    UnaryFn (fun z => p.eval (F z)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).of_eq (fun z => by simp)
  | monomial n a => exact ((UnaryFn.const a).mul (hF.pow_const n)).of_eq (fun z => by simp)

theorem compactPacketRadius_unary {K : List Bool → Nat} {desc total : List Bool → List Bool}
    (hk : UnaryFn K) (hx : desc ∈ FP) (hn : total ∈ FP) :
    UnaryFn (fun z => compactPacketRadius (K z) (desc z) (total z)) :=
  hk.max (((UnaryFn.length hx).add (UnaryFn.const 1)).max
    (((UnaryFn.length hn).add (UnaryFn.const 1)).max
      ((UnaryFn.length (Cobham.pairFn_mem_FP hx hn)).add (UnaryFn.const 1))))

theorem compactPacketDeadline_unary (j : Nat) (p : Polynomial Nat)
    {desc total : List Bool → List Bool} (hx : desc ∈ FP) (hn : total ∈ FP) :
    UnaryFn (fun z => compactPacketDeadline j p (desc z) (total z)) := by
  let c := UnaryFn.const
  let hp := UnaryFn.length (Cobham.pairFn_mem_FP hx hn)
  let ht := compactEval_unary p hp
  let hb := UnaryFn.length hn
  have hmacro : UnaryFn (fun z => macroBound (j+1) (p.eval (pair (desc z) (total z)).length)) :=
    (c (16*(j+2))).mul (ht.add (c 1))
  have hcost : UnaryFn (fun z => packedReplayCost j (p.eval (pair (desc z) (total z)).length)) :=
    (((c 2).mul (ht.mul hmacro)).add (c (3*j))).add (c 10)
  exact (c 1).add (((hb.add hp).add (c 6)).add hcost)

theorem compactPacketWidth_unary {U K : List Bool → Nat} (j : Nat) (p : Polynomial Nat)
    {desc total : List Bool → List Bool} (hu : UnaryFn U) (hk : UnaryFn K)
    (hx : desc ∈ FP) (hn : total ∈ FP) :
    UnaryFn (fun z => compactPacketWidth (U z) j (K z) p (desc z) (total z)) :=
  (hu.add (UnaryFn.const 1)).max
    ((compactPacketRadius_unary hk hx hn).add (compactPacketDeadline_unary j p hx hn)).size

/-- Fixed genuine compiler descriptor and its real constant phase. On an
actual packet, little-endian total.length bits are consumed directly. -/
noncomputable def compactFixedWorker {j : Nat} (D : TM j) (p : Polynomial Nat)
    (k : Nat) (z : List Bool) : List Bool :=
  let packet := pairFst (pairFst z)
  let code := pairSnd (pairFst z)
  let n := pairSnd packet
  let raw := fixedNativeDesc D
  let desc := encodeDesc raw
  let w := compactPacketWidth raw.w j k p desc n
  virtualTrialDispatcher w k raw.w code (fixedNativePhase D)
    (Nat.toBits w (compactPacketDeadline j p desc n)) desc n (pairSnd z)

theorem compactFixedWorker_mem_FP {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) :
    compactFixedWorker D p k ∈ FP := by
  have packet := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have code := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have n := mem_FP_comp packet pairSnd_mem_FP
  have desc := constFn_mem_FP (encodeDesc (fixedNativeDesc D))
  have hu := UnaryFn.const (fixedNativeDesc D).w
  have hk := UnaryFn.const k
  have hw := compactPacketWidth_unary j p hu hk desc n
  have hd := compactPacketDeadline_unary j p desc n
  exact virtualTrialDispatcher_mem_FP hw hk hu code (constFn_mem_FP _)
    (fixedNatBits_mem_FP hw hd) desc n pairSnd_mem_FP

theorem compactFixedWorker_same_code {j : Nat} (D : TM j) (p : Polynomial Nat)
    (k pad : Nat) (code row : List Bool) :
    let junk := List.replicate pad false
    compactFixedWorker D p k (pair (pair (fixedNativePacket D junk) code) row) =
      fixedNativeWorker D p k (pair (pair junk code) row) := by
  dsimp only
  unfold compactFixedWorker fixedNativeWorker
  simp only [pairFst_pair,pairSnd_pair]
  unfold fixedNativePacket fixedNativeWhole
  simp only [pairSnd_pair]
  exact virtualTrialDispatcher_exact (fixedNativeDesc D) _ _ _ _ _ _ _

end PNPBlueprint.FixedAlternation.NativeSafety


namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

def compactOwnDomain {j : Nat} (D : TM j) (x : List Bool) : Prop :=
  canonicalCircuitPair x ∧ pairFst x = encodeDesc (fixedNativeDesc D) ∧
  ((pairSnd x).reverse)[0]?.getD false = true ∧
  binaryWordLE (encodeDesc (fixedNativeDesc D)).length.bits.reverse (pairSnd x).reverse

theorem compactOwnDomain_FP {j : Nat} (D : TM j) : FPPred (compactOwnDomain D) := by
  let len := mem_FP_comp pairSnd_mem_FP reverse_mem_FP
  exact canonicalCircuitPair_FP.and ((nativeStepWordEq_FP pairFst_mem_FP (constFn_mem_FP _)).and
    ((FPPred.getBit len (UnaryFn.const 0)).and (binaryWordLE_FP (constFn_mem_FP _) len)))

private theorem compactBits_last (n : Nat) (hn : n ≠ 0) :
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

theorem compactOwnDomain_own {j : Nat} (D : TM j) (pad : Nat) :
    compactOwnDomain D (selfPacket (nativePackedCompilerTM D) pad) := by
  let desc := encodeDesc (fixedNativeDesc D)
  let n := (desc++List.replicate pad false).length
  change compactOwnDomain D (pair desc n.bits)
  unfold compactOwnDomain canonicalCircuitPair
  simp only [pairFst_pair,pairSnd_pair]
  have hd : desc.length ≤ n := by simp [n]
  have ht : 0 < desc.length := by
    unfold desc encodeDesc TMDesc.syms
    simp only [List.flatMap_append,List.length_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,Γw.length_encode]
    omega
  refine ⟨by trivial,by trivial,compactBits_last n (by omega),?_⟩
  rw [binaryWordLE_exact]
  change Nat.fromBitsLE desc.length.bits ≤ Nat.fromBitsLE n.bits
  simpa only [Nat.fromBitsLE_bits] using hd

noncomputable def compactOwnRowLength {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (x : List Bool) : Nat :=
  trialBitLength k (compactPacketWidth (fixedNativeDesc D).w j k p
    (encodeDesc (fixedNativeDesc D)) (pairSnd x))

theorem compactOwnRowLength_unary {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) :
    UnaryFn (compactOwnRowLength D p k) :=
  rawTrialLen_unary (compactPacketWidth_unary j p (UnaryFn.const _) (UnaryFn.const k)
    (constFn_mem_FP _) pairSnd_mem_FP) (UnaryFn.const k)

theorem compactOwnRowLength_poly {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) :
    ∃ r : Polynomial Nat, ∀ x, compactOwnRowLength D p k x ≤ r.eval x.length := by
  obtain ⟨tapes,M,r,h⟩ := mem_FP_iff_computesInTime_polynomial.mp
    (compactOwnRowLength_unary D p k).mem_FP
  exact ⟨r,fun x => by simpa only [List.length_replicate] using h.output_length_le x⟩

theorem compactFixedWorker_wrong_length {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (packet code row : List Bool) (h : row.length ≠ compactOwnRowLength D p k packet) :
    compactFixedWorker D p k (pair (pair packet code) row) = [true] := by
  unfold compactOwnRowLength at h
  unfold compactFixedWorker virtualTrialDispatcher
  simp only [pairFst_pair,pairSnd_pair,rawInitTagOK,rawForbidTagOK,rawStepTagOK,h,false_and,ite_false]

private theorem compactWorker_singleton {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (z : List Bool) : ∃ b : Bool, compactFixedWorker D p k z = [b] := by
  classical
  unfold compactFixedWorker virtualTrialDispatcher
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

def compactOwnPBody {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) : Language :=
  {z | compactOwnDomain D (pairFst (pairFst z)) ∧ (compactFixedWorker D p k z).head?.getD false = true}

theorem compactOwnPBody_P {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) :
    compactOwnPBody D p k ∈ P := by
  have hp := (compactOwnDomain_FP D).comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  have hb := (FPPred.getBit (compactFixedWorker_mem_FP D p k) (UnaryFn.const 0)).of_iff (fun z => by
    change (compactFixedWorker D p k z)[0]?.getD false = true ↔
      (compactFixedWorker D p k z).head?.getD false = true
    cases compactFixedWorker D p k z <;> rfl)
  exact (hp.and hb).mem_P

def compactOwnLanguage {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (budget : Polynomial Nat) : Language :=
  {packet | compactOwnDomain D packet ∧ ∃ code : List Bool, code.length ≤ budget.eval packet.length ∧
    ∀ row : List Bool, row.length = compactOwnRowLength D p k packet →
      compactFixedWorker D p k (pair (pair packet code) row) = [true]}

theorem compactOwnLanguage_SigmaP_two {j : Nat} (D : TM j) (p : Polynomial Nat)
    (k : Nat) (budget : Polynomial Nat) :
    compactOwnLanguage D p k budget ∈ SigmaP 2 := by
  obtain ⟨q,hq⟩ := compactOwnRowLength_poly D p k
  rw [show (2 : Nat) = 1+1 from rfl,SigmaP_succ,PiP_one]
  refine ⟨budget,polyForallLang q (compactOwnPBody D p k),
    ⟨q,compactOwnPBody D p k,compactOwnPBody_P D p k,rfl⟩,?_⟩
  ext packet
  change (compactOwnDomain D packet ∧ ∃ code : List Bool, code.length ≤ budget.eval packet.length ∧ _) ↔ _
  simp only [mem_polyExistsLang,mem_polyForallLang,compactOwnPBody,Set.mem_setOf_eq,pairFst_pair]
  constructor
  · rintro ⟨dom,code,hc,hu⟩
    refine ⟨code,hc,fun row _ => ⟨dom,?_⟩⟩
    by_cases hL : row.length = compactOwnRowLength D p k packet
    · rw [hu row hL]; rfl
    · rw [compactFixedWorker_wrong_length D p k packet code row hL]; rfl
  · rintro ⟨code,hc,hu⟩
    refine ⟨(hu [] (Nat.zero_le _)).1,code,hc,fun row hL => ?_⟩
    have hle : row.length ≤ q.eval (pair packet code).length := by
      rw [hL]
      exact (hq packet).trans (polynomial_eval_mono_nat q (by rw [pair_length]; omega))
    have hb := (hu row hle).2
    obtain ⟨b,hb'⟩ := compactWorker_singleton D p k (pair (pair packet code) row)
    rw [hb'] at hb
    exact hb'.trans (congrArg (fun x : Bool => [x]) hb)

theorem compactOwnLanguage_exact {j : Nat} (D : TM j) (p budget : Polynomial Nat)
    (k pad : Nat) :
    let packet := selfPacket (nativePackedCompilerTM D) pad
    let junk := List.replicate pad false
    let raw := fixedNativeDesc D
    let d := fixedNativeDeadline D p junk
    let w := fixedNativeWidth D p k junk
    packet ∈ compactOwnLanguage D p k budget ↔
      ∃ C : RawCircuit, C.encode.length ≤ budget.eval packet.length ∧
      ∀ row, row.length = trialBitLength k w →
        testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w
          (nativeTrialDecodeState raw) (invariantOfCode (k:=k) raw w C) row = true := by
  dsimp only
  let junk := List.replicate pad false
  let pack := selfPacket (nativePackedCompilerTM D) pad
  have hp : pack = fixedNativePacket D junk := rfl
  have hl : compactOwnRowLength D p k pack = trialBitLength k (fixedNativeWidth D p k junk) := by
    unfold compactOwnRowLength
    rw [hp]
    unfold fixedNativePacket
    rw [pairSnd_pair]
    rfl
  change (compactOwnDomain D pack ∧ ∃ code : List Bool, code.length ≤ budget.eval pack.length ∧ _) ↔ _
  constructor
  · rintro ⟨_,code,hc,hu⟩
    have hpass : ∀ row, row.length = trialBitLength k (fixedNativeWidth D p k junk) →
        fixedNativeWorker D p k (pair (pair junk code) row) = [true] := by
      intro row e
      rw [← compactFixedWorker_same_code D p k pad code row,← hp]
      exact hu row (e.trans hl.symm)
    obtain ⟨C,rfl⟩ := fixedNativePassing_extract_code D p k junk code hpass
    refine ⟨C,hc,fun row e => ?_⟩
    have H := fixedNativeWorker_testTrial D p k junk row C
    rw [hpass row e] at H
    exact (List.cons.inj H).1.symm
  · rintro ⟨C,hc,hu⟩
    refine ⟨compactOwnDomain_own D pad,C.encode,hc,fun row e => ?_⟩
    change compactFixedWorker D p k (pair (pair pack C.encode) row) = [true]
    rw [hp,compactFixedWorker_same_code D p k pad C.encode row,
      fixedNativeWorker_testTrial D p k junk row C,hu row (e.trans hl)]

end PNPBlueprint.FixedAlternation.NativeSafety


namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

theorem compactFixedWorker_time {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) :
    ∃ (tapes : Nat) (M : TM tapes) (q : Polynomial Nat),
      M.ComputesInTime (compactFixedWorker D p k) q.eval :=
  mem_FP_iff_computesInTime_polynomial.mp (compactFixedWorker_mem_FP D p k)

/-- Every charged deterministic branch is polynomial in the original short
packet's length, not in the bit-length field's numeric value. -/
theorem compactFixedWorker_branch_time {j : Nat} (D : TM j) (p budget : Polynomial Nat) (k : Nat) :
    ∃ (tapes : Nat) (M : TM tapes) (q : Polynomial Nat),
    ∀ packet code row : List Bool, code.length ≤ budget.eval packet.length →
      row.length = compactOwnRowLength D p k packet →
      ∃ f t, t ≤ q.eval packet.length ∧
        M.reachesIn t (M.initCfg (pair (pair packet code) row)) f ∧ M.halted f ∧
        f.output.HasOutput (compactFixedWorker D p k (pair (pair packet code) row)) := by
  obtain ⟨r,hr⟩ := compactOwnRowLength_poly D p k
  obtain ⟨tapes,M,q,hM⟩ := compactFixedWorker_time D p k
  let b : Polynomial Nat := Polynomial.C 4 * Polynomial.X + Polynomial.C 6 + Polynomial.C 2 * budget + r
  refine ⟨tapes,M,q.comp b,?_⟩
  intro packet code row hc hrow
  obtain ⟨f,t,ht,he,hh,ho⟩ := hM (pair (pair packet code) row)
  have hlen : (pair (pair packet code) row).length ≤ b.eval packet.length := by
    have hb := (hrow.le.trans (hr packet))
    simp only [pair_length,b,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    omega
  have heval : q.eval (pair (pair packet code) row).length ≤ (q.comp b).eval packet.length := by
    rw [Polynomial.eval_comp]
    exact polynomial_eval_mono_nat q hlen
  exact ⟨f,t,ht.trans heval,he,hh,ho⟩

theorem compactOwnLanguage_sound {j : Nat} (D : TM j) (p budget : Polynomial Nat)
    (k pad : Nat) (hk : 0 < k)
    {T : Nat} {cf : Cfg j D.Q}
    (hT : T ≤ p.eval (selfPacket (nativePackedCompilerTM D) pad).length)
    (hrun : D.reachesIn T (D.initCfg (selfPacket (nativePackedCompilerTM D) pad)) cf)
    (hhalt : D.halted cf) (hYes : cf.output.cells 1 = Γ.one) :
    selfPacket (nativePackedCompilerTM D) pad ∉ compactOwnLanguage D p k budget := by
  intro hMem
  obtain ⟨C,_,hC⟩ := (compactOwnLanguage_exact D p budget k pad).mp hMem
  let junk := List.replicate pad false
  let raw := fixedNativeDesc D
  let B := fixedNativeRadius D k junk
  let d := fixedNativeDeadline D p junk
  let w := fixedNativeWidth D p k junk
  obtain ⟨u,hu,f,hr,hf,hv⟩ := rawCompiler_checkpoint_residual D junk hrun hhalt
  have hu' : u ≤ d := by
    apply hu.trans
    change 1 + nativePackedTailCost (fixedNativeWhole D junk).length.bits.length
      (fixedNativePacket D junk).length j T ≤ fixedNativeDeadline D p junk
    change T ≤ p.eval (fixedNativePacket D junk).length at hT
    unfold fixedNativeDeadline nativePackedTailCost packedReplayCost Complexity.NTM.SingleTape.macroBound
    gcongr
  have hkB : k ≤ B+d := (le_max_left _ _).trans (Nat.le_add_right _ _)
  exact (nativeBoundedRawTrial_rejects raw (rawCompilerCheckpoint D junk) f B d u
    (invariantOfCode (k:=k) raw w C) hk hkB (fixedNativeRadius_heads D k junk) hr hu' hf hC)
    (hv.mpr hYes)

end PNPBlueprint.FixedAlternation.NativeSafety

#print axioms PNPBlueprint.FixedAlternation.NativeSafety.compactFixedWorker_branch_time
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.compactOwnLanguage_sound
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.compactFixedWorker_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.compactFixedWorker_same_code
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.compactOwnDomain_own
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.compactOwnLanguage_SigmaP_two
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.compactOwnLanguage_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.compactOwnRowLength_poly
