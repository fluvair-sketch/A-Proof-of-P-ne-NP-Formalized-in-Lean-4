import PNPBlueprint.SingleClockRawOriginalDispatcherFP
import Complexitylib.Classes.P.NormalForm
import Complexitylib.Classes.P.DecisionFn
import Complexitylib.Classes.PH

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham Complexity.NTM.SingleTape

private theorem nativePolyEval_unary (p : Polynomial Nat) {F : List Bool → Nat} (hF : UnaryFn F) :
    UnaryFn (fun z => p.eval (F z)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).of_eq (fun z => by simp)
  | monomial n a =>
    exact ((UnaryFn.const a).mul (hF.pow_const n)).of_eq (fun z => by simp)

noncomputable def fixedNativeDesc {j : Nat} (D : TM j) : TMDesc :=
  (nativePackedCompilerTM D).descOfTM

noncomputable def fixedNativeWhole {j : Nat} (D : TM j) (junk : List Bool) : List Bool :=
  encodeDesc (fixedNativeDesc D) ++ junk

noncomputable def fixedNativePacket {j : Nat} (D : TM j) (junk : List Bool) : List Bool :=
  pair (encodeDesc (fixedNativeDesc D)) (fixedNativeWhole D junk).length.bits

/-- Actual heads at the real recovered checkpoint; max with k pays for
the distinct INIT address row, not for an additional guessed field. -/
noncomputable def fixedNativeRadius {j : Nat} (D : TM j) (k : Nat) (junk : List Bool) : Nat :=
  max k (max ((encodeDesc (fixedNativeDesc D)).length+1)
    (max ((fixedNativeWhole D junk).length.bits.length+1) ((fixedNativePacket D junk).length+1)))

/-- Exact original bound on replay and readout, instantiated by the
source machine's polynomial on its true short paired input. -/
noncomputable def fixedNativeDeadline {j : Nat} (D : TM j) (p : Polynomial Nat) (junk : List Bool) : Nat :=
  1 + nativePackedTailCost (fixedNativeWhole D junk).length.bits.length
    (fixedNativePacket D junk).length j (p.eval (fixedNativePacket D junk).length)

noncomputable def fixedNativeWidth {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (junk : List Bool) : Nat :=
  nativeTrialWidth (fixedNativeDesc D) (fixedNativeRadius D k junk) (fixedNativeDeadline D p junk)

theorem fixedNativeWhole_mem_FP {j : Nat} (D : TM j) : fixedNativeWhole D ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) id_mem_FP

theorem fixedNativePacket_mem_FP {j : Nat} (D : TM j) : fixedNativePacket D ∈ FP :=
  Cobham.pairFn_mem_FP (constFn_mem_FP _) (bits_mem_FP (UnaryFn.length (fixedNativeWhole_mem_FP D)))

theorem fixedNativeRadius_unary {j : Nat} (D : TM j) (k : Nat) :
    UnaryFn (fixedNativeRadius D k) := by
  let c := UnaryFn.const
  let hbits := UnaryFn.length (bits_mem_FP (UnaryFn.length (fixedNativeWhole_mem_FP D)))
  let hp := UnaryFn.length (fixedNativePacket_mem_FP D)
  exact (c k).max ((c _).max ((hbits.add (c 1)).max (hp.add (c 1))))

theorem fixedNativeDeadline_unary {j : Nat} (D : TM j) (p : Polynomial Nat) :
    UnaryFn (fixedNativeDeadline D p) := by
  let c := UnaryFn.const
  let hp := UnaryFn.length (fixedNativePacket_mem_FP D)
  let ht := nativePolyEval_unary p hp
  let hb := UnaryFn.length (bits_mem_FP (UnaryFn.length (fixedNativeWhole_mem_FP D)))
  have hmacro : UnaryFn (fun z => macroBound (j+1) (p.eval (fixedNativePacket D z).length)) :=
    (c (16*(j+2))).mul (ht.add (c 1))
  have hcost : UnaryFn (fun z => packedReplayCost j (p.eval (fixedNativePacket D z).length)) :=
    (((c 2).mul (ht.mul hmacro)).add (c (3*j))).add (c 10)
  exact (c 1).add (((hb.add hp).add (c 6)).add hcost)

theorem fixedNativeWidth_unary {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) :
    UnaryFn (fixedNativeWidth D p k) :=
  (UnaryFn.const ((fixedNativeDesc D).w+1)).max
    ((fixedNativeRadius_unary D k).add (fixedNativeDeadline_unary D p)).size

theorem fixedNativeDepth_fits {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (junk : List Bool) :
    fixedNativeDeadline D p junk < 2^(fixedNativeWidth D p k junk) := by
  apply (Nat.le_add_left _ _).trans_lt
  apply (Nat.lt_size_self _).trans_le
  exact Nat.pow_le_pow_right (by decide) (le_max_right _ _)

theorem fixedNativeRadius_heads {j : Nat} (D : TM j) (k : Nat) (junk : List Bool) :
    metaAtMost (fixedNativeRadius D k junk) (viewMeta (rawCompilerCheckpoint D junk)) := by
  obtain ⟨hi,_,hw,ho⟩ := rawCompiler_checkpoint_heads D junk
  unfold metaAtMost viewMeta fixedNativeRadius
  dsimp only
  change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
  rw [hi,hw,ho]
  exact ⟨(le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩

end PNPBlueprint.FixedAlternation.NativeSafety


namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

noncomputable def fixedNativePhase {j : Nat} (D : TM j) : List Bool :=
  Nat.toBits ((fixedNativeDesc D).w+1) (rawCompilerCheckpoint D []).state.val

theorem fixedNativePhase_decodes {j : Nat} (D : TM j) :
    Nat.fromBits (fixedNativePhase D) = (rawCompilerCheckpoint D []).state.val := by
  unfold fixedNativePhase
  apply Nat.fromBits_toBits
  change (rawCompilerCheckpoint D []).state.val < 2^((fixedNativeDesc D).w+1)
  have hv : (rawCompilerCheckpoint D []).state.val < 2^(fixedNativeDesc D).w+1 :=
    (rawCompilerCheckpoint D []).state.isLt
  rw [Nat.pow_succ]
  have hp := Nat.two_pow_pos (fixedNativeDesc D).w
  omega

/-- Physical worker receives exactly ((junk, guessed code), one trial row).
The canonical description, phase, clock width and length all come from
deterministic original producers; none introduce a witness or oracle. -/
noncomputable def fixedNativeWorker {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (z : List Bool) : List Bool :=
  let x := pairFst (pairFst z)
  let c := pairSnd (pairFst z)
  let w := fixedNativeWidth D p k x
  rawOriginalTrialDispatcher w k c (fixedNativePhase D)
    (Nat.toBits w (fixedNativeDeadline D p x)) (fixedNativeWhole D x) (pairSnd z)

theorem fixedNativeWorker_mem_FP {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) :
    fixedNativeWorker D p k ∈ FP := by
  have hx := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hc := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hw := (fixedNativeWidth_unary D p k).comp hx
  have hd := (fixedNativeDeadline_unary D p).comp hx
  exact rawOriginalTrialDispatcher_mem_FP hw (UnaryFn.const k) hc
    (constFn_mem_FP _) (fixedNatBits_mem_FP hw hd) (mem_FP_comp hx (fixedNativeWhole_mem_FP D))
    pairSnd_mem_FP

theorem fixedNativeWorker_time {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) :
    ∃ (tapes : Nat) (M : TM tapes) (q : Polynomial Nat),
      M.ComputesInTime (fixedNativeWorker D p k) q.eval :=
  mem_FP_iff_computesInTime_polynomial.mp (fixedNativeWorker_mem_FP D p k)

theorem fixedNativeWorker_testTrial {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (junk row : List Bool) (c : RawCircuit) :
    let raw := fixedNativeDesc D
    let d := fixedNativeDeadline D p junk
    let w := fixedNativeWidth D p k junk
    fixedNativeWorker D p k (pair (pair junk c.encode) row) =
      [testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w
        (nativeTrialDecodeState raw) (invariantOfCode (k:=k) raw w c) row] := by
  dsimp only
  unfold fixedNativeWorker
  simp only [pairFst_pair,pairSnd_pair]
  let raw := fixedNativeDesc D
  let d := fixedNativeDeadline D p junk
  let w := fixedNativeWidth D p k junk
  have hw : raw.w ≤ w := (Nat.le_succ _).trans (le_max_left _ _)
  have hphase : (fixedNativePhase D).length ≤ w := by
    unfold fixedNativePhase
    rw [Nat.length_toBits]
    exact le_max_left _ _
  rw [show fixedNativeWhole D junk = encodeDesc raw ++ junk from rfl,
    rawOriginalTrialDispatcher_exact raw w k d (fixedNativePhase D) junk row c
      (TM.descOfTM_wf (nativePackedCompilerTM D)) hw hphase (fixedNativeDepth_fits D p k junk)]
  rw [fixedNativePhase_decodes]
  exact congrArg (fun b : Bool => [b]) (nativeOneCodeChecker_exact k D junk row
    (fixedNativeRadius D k junk) d c)

theorem fixedNativeTrialLength_unary {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) :
    UnaryFn (fun junk => trialBitLength k (fixedNativeWidth D p k junk)) :=
  rawTrialLen_unary (fixedNativeWidth_unary D p k) (UnaryFn.const k)

theorem fixedNativeTrialLength_poly {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) :
    ∃ q : Polynomial Nat, ∀ junk, trialBitLength k (fixedNativeWidth D p k junk) ≤ q.eval junk.length := by
  obtain ⟨tapes,M,q,hM⟩ := mem_FP_iff_computesInTime_polynomial.mp
    (fixedNativeTrialLength_unary D p k).mem_FP
  exact ⟨q,fun x => by simpa only [List.length_replicate] using hM.output_length_le x⟩

/-- A failed trial decoder contributes true, independently of whether the
candidate code would have decoded. This is crucial for the real PH at-most
length universal to agree with the original exact-length universal. -/
theorem fixedNativeWorker_wrong_length {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (junk c row : List Bool) (h : row.length ≠ trialBitLength k (fixedNativeWidth D p k junk)) :
    fixedNativeWorker D p k (pair (pair junk c) row) = [true] := by
  unfold fixedNativeWorker rawOriginalTrialDispatcher
  simp only [pairFst_pair,pairSnd_pair,rawInitTagOK,rawForbidTagOK,rawStepTagOK,h,false_and,ite_false]

def fixedNativeWorkerAccept {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) : Language :=
  {z | (fixedNativeWorker D p k z).head?.getD false = true}

theorem fixedNativeWorkerAccept_P {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat) :
    fixedNativeWorkerAccept D p k ∈ P := by
  apply FPPred.mem_P
  apply (FPPred.getBit (fixedNativeWorker_mem_FP D p k) (UnaryFn.const 0)).of_iff
  intro z
  change _ ↔ (fixedNativeWorker D p k z).head?.getD false = true
  cases fixedNativeWorker D p k z <;> rfl

/-- Precisely the declared two physical quantifiers, with no acceptance or
supply premise smuggled into the base predicate. -/
def fixedNativeAlternatingLanguage {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (budget : Polynomial Nat) : Language :=
  {junk | ∃ code : List Bool, code.length ≤ budget.eval junk.length ∧
    ∀ row : List Bool, row.length = trialBitLength k (fixedNativeWidth D p k junk) →
      fixedNativeWorker D p k (pair (pair junk code) row) = [true]}

private theorem fixedWorker_singleton {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (z : List Bool) : ∃ b : Bool, fixedNativeWorker D p k z = [b] := by
  classical
  unfold fixedNativeWorker rawOriginalTrialDispatcher
  dsimp only
  split
  · unfold initGuardedFieldsCall
    split <;> exact ⟨_,rfl⟩
  · split
    · unfold stepOriginalFieldsCall
      split <;> exact ⟨_,rfl⟩
    · split
      · unfold rawForbidLiteralArm
        split <;> exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩

theorem fixedNativeAlternatingLanguage_SigmaP_two {j : Nat} (D : TM j) (p : Polynomial Nat)
    (k : Nat) (budget : Polynomial Nat) :
    fixedNativeAlternatingLanguage D p k budget ∈ SigmaP 2 := by
  obtain ⟨q,hq⟩ := fixedNativeTrialLength_poly D p k
  rw [show (2 : Nat) = 1+1 from rfl,SigmaP_succ,PiP_one]
  refine ⟨budget,polyForallLang q (fixedNativeWorkerAccept D p k),
    ⟨q,fixedNativeWorkerAccept D p k,fixedNativeWorkerAccept_P D p k,rfl⟩,?_⟩
  ext junk
  change (∃ code : List Bool, code.length ≤ budget.eval junk.length ∧ _) ↔ _
  simp only [mem_polyExistsLang,mem_polyForallLang,fixedNativeWorkerAccept,Set.mem_setOf_eq]
  constructor
  · rintro ⟨code,hc,hu⟩
    refine ⟨code,hc,fun row _ => ?_⟩
    by_cases hL : row.length = trialBitLength k (fixedNativeWidth D p k junk)
    · rw [hu row hL]; rfl
    · rw [fixedNativeWorker_wrong_length D p k junk code row hL]; rfl
  · rintro ⟨code,hc,hu⟩
    refine ⟨code,hc,fun row hL => ?_⟩
    have hle : row.length ≤ q.eval (pair junk code).length := by
      rw [hL]
      exact (hq junk).trans (polynomial_eval_mono_nat q (by
        simp [pair,List.length_append]; omega))
    have hb := hu row hle
    obtain ⟨b,hb'⟩ := fixedWorker_singleton D p k (pair (pair junk code) row)
    rw [hb'] at hb
    exact hb'.trans (congrArg (fun x : Bool => [x]) hb)

end PNPBlueprint.FixedAlternation.NativeSafety


namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham Complexity.NTM.SingleTape

/-- Even though the existential machine guesses arbitrary bytes, success on
one *actual* distinct INIT trial forces exactly one canonical RawCircuit.
No extra syntactic watcher or additional guessing phase is needed. -/
theorem fixedNativePassing_extract_code {j : Nat} (D : TM j) (p : Polynomial Nat) (k : Nat)
    (junk code : List Bool)
    (allPass : ∀ row : List Bool, row.length = trialBitLength k (fixedNativeWidth D p k junk) →
      fixedNativeWorker D p k (pair (pair junk code) row) = [true]) :
    ∃ C : RawCircuit, code = C.encode := by
  classical
  let raw := fixedNativeDesc D
  let d := fixedNativeDeadline D p junk
  let B := fixedNativeRadius D k junk
  let w := fixedNativeWidth D p k junk
  let a : Fin k → Writable := fun i => .work i.val
  have htrial : trialAtMost B d (.initial a : Trial k raw.toTM.Q) := by
    intro i
    change i.val ≤ B+d
    exact ((Nat.le_of_lt i.isLt).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
  obtain ⟨row,hlen,hdec⟩ := nativeTrialCodecCovers raw B d (.initial a) htrial
  change row.length = trialBitLength k w at hlen
  change decodeTrialBits w (nativeTrialDecodeState raw) row = some (.initial a) at hdec
  have hpass := allPass row hlen
  have hInit := (rawInitTagOK_exact raw w k row).mpr ⟨a,hdec⟩
  change rawInitTagOK (fixedNativeWidth D p k junk) k row at hInit
  unfold fixedNativeWorker rawOriginalTrialDispatcher at hpass
  simp only [pairFst_pair,pairSnd_pair,if_pos hInit] at hpass
  rw [show fixedNativeWhole D junk = encodeDesc raw ++ junk from rfl,
    (stepDescPrefixSuffix_exact raw junk).1,(stepDescPrefixSuffix_exact raw junk).2] at hpass
  change initGuardedFieldsCall w k code (fixedNativePhase D) (encodeDesc raw) junk row = [true] at hpass
  unfold initGuardedFieldsCall at hpass
  have ha := decoded_initial_addr _ row a hdec
  have hdist : distinctB (initialAddr (k:=k) w row) = true := by
    rw [← ha,distinctB_correct]
    intro i j e
    exact Fin.ext (Writable.work.inj e)
  have g := (initGuard_exact w code row hlen).mpr hdist
  rw [if_pos g] at hpass
  have hhead := List.cons.inj hpass |>.1
  generalize zEq : strictCircuitResult _ = vals at hhead
  have hfull : ∃ b, vals = [b] := by
    cases vals with
    | nil => cases hhead
    | cons b bs =>
      -- The strict evaluator emits either no byte or exactly one byte.
      have H : (strictCircuitResult (pair code (initFPLiteral w k (fixedNativePhase D)
        (encodeDesc raw) junk row))).length ≤ 1 := by
        unfold strictCircuitResult checkedCircuitInnerResult
        split
        · split <;> simp
        · simp
      rw [zEq] at H
      have e : bs = [] := by
        apply List.length_eq_zero_iff.mp
        change Nat.succ bs.length ≤ Nat.succ 0 at H
        exact Nat.le_zero.mp (Nat.le_of_succ_le_succ H)
      exact ⟨b,by rw [e]⟩
  obtain ⟨b,hb⟩ := hfull
  have he := zEq.trans hb
  obtain ⟨C,x,hx,_⟩ := strictCircuitResult_sound _ _ he
  exact ⟨C,by simpa only [pairFst_pair] using congrArg pairFst hx⟩

/-- Native acceptance of the shortened source packet is incompatible with
any successful same-code bounded universal challenge, with the original
deadline really obtained from its charged machine and no safety contract. -/
theorem fixedNativeAlternating_sound {j : Nat} (D : TM j) (p budget : Polynomial Nat)
    (k : Nat) (junk : List Bool) (hk : 0 < k)
    {T : Nat} {cf : Cfg j D.Q} (hT : T ≤ p.eval (fixedNativePacket D junk).length)
    (hD : D.reachesIn T (D.initCfg (fixedNativePacket D junk)) cf)
    (hH : D.halted cf) (hYes : cf.output.cells 1 = Γ.one) :
    junk ∉ fixedNativeAlternatingLanguage D p k budget := by
  rintro ⟨code,_,hpass⟩
  obtain ⟨C,rfl⟩ := fixedNativePassing_extract_code D p k junk code hpass
  let raw := fixedNativeDesc D
  let d := fixedNativeDeadline D p junk
  let B := fixedNativeRadius D k junk
  let w := fixedNativeWidth D p k junk
  have hc : ∀ row : List Bool, row.length = trialBitLength k w →
      testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w
        (nativeTrialDecodeState raw) (invariantOfCode (k:=k) raw w C) row = true := by
    intro row hr
    have ht := fixedNativeWorker_testTrial D p k junk row C
    rw [hpass row hr] at ht
    exact (List.cons.inj ht).1.symm
  obtain ⟨u,hu,f,hr,hf,hv⟩ := rawCompiler_checkpoint_residual D junk hD hH
  have hu' : u ≤ d := by
    apply hu.trans
    change 1 + nativePackedTailCost (fixedNativeWhole D junk).length.bits.length
      (fixedNativePacket D junk).length j T ≤ fixedNativeDeadline D p junk
    unfold fixedNativeDeadline nativePackedTailCost packedReplayCost macroBound
    gcongr
  have hkB : k ≤ B+d := (le_max_left _ _).trans (Nat.le_add_right _ _)
  exact (nativeBoundedRawTrial_rejects raw (rawCompilerCheckpoint D junk) f B d u
    (invariantOfCode (k:=k) raw w C) hk hkB (fixedNativeRadius_heads D k junk) hr hu' hf hc)
    (hv.mpr hYes)

/-- A single short code which really satisfies the original safety rows is
sufficient. Existence of such a code is the external supply question. -/
theorem fixedNativeAlternating_complete_of_code {j : Nat} (D : TM j) (p budget : Polynomial Nat)
    (k : Nat) (junk : List Bool) (C : RawCircuit) (hsize : C.encode.length ≤ budget.eval junk.length)
    (hsafe : ∀ row, row.length = trialBitLength k (fixedNativeWidth D p k junk) →
      testTrialBits (fixedNativeDesc D).toTM (rawCompilerCheckpoint D junk)
        (fixedNativeDeadline D p junk) (fixedNativeWidth D p k junk)
        (nativeTrialDecodeState (fixedNativeDesc D))
        (invariantOfCode (k:=k) (fixedNativeDesc D) (fixedNativeWidth D p k junk) C) row = true) :
    junk ∈ fixedNativeAlternatingLanguage D p k budget := by
  refine ⟨C.encode,hsize,fun row hr => ?_⟩
  rw [fixedNativeWorker_testTrial D p k junk row C,hsafe row hr]

end PNPBlueprint.FixedAlternation.NativeSafety


namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

theorem fixedNativeAlternating_iff_sameCode {j : Nat} (D : TM j) (p budget : Polynomial Nat)
    (k : Nat) (junk : List Bool) :
    let raw := fixedNativeDesc D
    let d := fixedNativeDeadline D p junk
    let w := fixedNativeWidth D p k junk
    junk ∈ fixedNativeAlternatingLanguage D p k budget ↔
      ∃ C : RawCircuit, C.encode.length ≤ budget.eval junk.length ∧
      ∀ row, row.length = trialBitLength k w →
        testTrialBits raw.toTM (rawCompilerCheckpoint D junk) d w
          (nativeTrialDecodeState raw) (invariantOfCode (k:=k) raw w C) row = true := by
  dsimp only
  constructor
  · rintro ⟨code,hs,ha⟩
    obtain ⟨C,rfl⟩ := fixedNativePassing_extract_code D p k junk code ha
    refine ⟨C,hs,fun row hlen => ?_⟩
    have e := fixedNativeWorker_testTrial D p k junk row C
    rw [ha row hlen] at e
    exact (List.cons.inj e).1.symm
  · rintro ⟨C,hs,hc⟩
    exact fixedNativeAlternating_complete_of_code D p budget k junk C hs hc

/-- Time on a genuine quantified path, charged against only the outer junk
length. Includes exact physical pairing cost, not a logical-only verifier. -/
theorem fixedNativeWorker_branch_time {j : Nat} (D : TM j) (p budget : Polynomial Nat) (k : Nat) :
    ∃ (tapes : Nat) (M : TM tapes) (bound : Polynomial Nat),
    ∀ junk code row : List Bool, code.length ≤ budget.eval junk.length →
      row.length = trialBitLength k (fixedNativeWidth D p k junk) →
      ∃ f t, t ≤ bound.eval junk.length ∧
        M.reachesIn t (M.initCfg (pair (pair junk code) row)) f ∧ M.halted f ∧
        f.output.HasOutput (fixedNativeWorker D p k (pair (pair junk code) row)) := by
  obtain ⟨r,hr⟩ := fixedNativeTrialLength_poly D p k
  obtain ⟨tapes,M,q,hM⟩ := fixedNativeWorker_time D p k
  let b : Polynomial Nat := Polynomial.C 4 * Polynomial.X + Polynomial.C 6 +
    Polynomial.C 2 * budget + r
  refine ⟨tapes,M,q.comp b,?_⟩
  intro junk code row hc hrow
  obtain ⟨f,t,ht,he,hh,ho⟩ := hM (pair (pair junk code) row)
  have hlen : (pair (pair junk code) row).length ≤ b.eval junk.length := by
    have hb := (hrow.le.trans (hr junk))
    simp only [pair_length,b,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    omega
  have heval : q.eval (pair (pair junk code) row).length ≤ (q.comp b).eval junk.length := by
    rw [Polynomial.eval_comp]
    exact polynomial_eval_mono_nat q hlen
  exact ⟨f,t,ht.trans heval,he,hh,ho⟩

end PNPBlueprint.FixedAlternation.NativeSafety

#print axioms PNPBlueprint.FixedAlternation.NativeSafety.fixedNativeWorker_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.fixedNativeWorker_time
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.fixedNativeWorker_testTrial
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.fixedNativeWorker_branch_time
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.fixedNativeAlternating_iff_sameCode
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.fixedNativeAlternatingLanguage_SigmaP_two
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.fixedNativePassing_extract_code
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.fixedNativeAlternating_sound
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.fixedNativeAlternating_complete_of_code
