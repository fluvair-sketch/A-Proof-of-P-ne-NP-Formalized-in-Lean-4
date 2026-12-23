import PNPBlueprint.SingleClockStepCellsFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

def headComplement (l : List Bool) := l.map Bool.not

@[simp] theorem headComplement_length (l : List Bool) :
    (headComplement l).length=l.length := by simp [headComplement]

theorem headComplement_value (l : List Bool) :
    Nat.fromBits (headComplement l)+Nat.fromBits l+1=2^l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold headComplement at ih
    cases b <;> simp only [headComplement,List.map_cons,Bool.not_false,Bool.not_true,
      Nat.fromBits,List.length_cons,List.length_map,pow_succ,Bool.false_eq_true,ite_false,ite_true,Nat.zero_mul,Nat.one_mul] <;> omega

private theorem headComplement_range (l : List Bool) :
    (List.range l.length).flatMap (fun i => [!l[i]?.getD false]) = headComplement l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ,
      List.singleton_append,ih,headComplement,List.map_cons]

theorem headComplement_mem_FP {l : List Bool → List Bool} (hl : l ∈ FP) :
    (fun z => headComplement (l z)) ∈ FP := by
  have hp := FPPred.getBit (mem_FP_comp pairFst_mem_FP hl) UnaryFn.index
  have hh := hp.ite_mem_FP (constFn_mem_FP [false]) (constFn_mem_FP [true])
  have hf : (fun z => [!(l (pairFst z))[(pairSnd z).length]?.getD false]) ∈ FP :=
    mem_FP_of_eq hh fun z => by cases H : (l (pairFst z))[(pairSnd z).length]?.getD false <;> simp [H]
  have h := flatMap_range_mem_FP hf (UnaryFn.length hl).mem_FP
  simpa only [List.length_replicate,Function.comp_apply,pairFst_pair,pairSnd_pair,
    headComplement_range] using h

def headAllZero (l : List Bool) : Prop :=
  ∀ i < l.length, l[i]?.getD false = false

theorem headAllZero_FP {l : List Bool → List Bool} (hl : l ∈ FP) :
    FPPred (fun z => headAllZero (l z)) := by
  have h := (FPPred.getBit (mem_FP_comp pairFst_mem_FP hl) UnaryFn.index).not
  apply (h.forall_lt (UnaryFn.length hl)).of_iff
  intro z
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,headAllZero]
  constructor
  · intro h i hi
    have b := h i hi
    cases H : (l z)[i]?.getD false
    · rfl
    · exact (b H).elim
  · intro h i hi
    rw [h i hi]
    decide

private theorem headAllZero_cons (b : Bool) (l : List Bool) :
    headAllZero (b::l) ↔ b=false ∧ headAllZero l := by
  unfold headAllZero
  simp only [List.length_cons]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa using h 0 (by omega)
    · intro i hi
      simpa only [List.getElem?_cons_succ] using h (i+1) (by omega)
  · rintro ⟨rfl,h⟩ i hi
    cases i
    · rfl
    · next i =>
      simpa only [List.getElem?_cons_succ] using h i (by omega)

theorem headAllZero_value (l : List Bool) :
    headAllZero l ↔ Nat.fromBits l=0 := by
  induction l with
  | nil => simp [headAllZero,Nat.fromBits]
  | cons b l ih =>
    rw [headAllZero_cons,ih]
    have hp := Nat.two_pow_pos l.length
    cases b <;> simp [Nat.fromBits] <;> omega

noncomputable def headPredWord (l : List Bool) : List Bool :=
  @ite _ (headAllZero l) (Classical.propDecidable _) l
    (headComplement (rippleMSB (headComplement l)))

theorem headPredWord_mem_FP {l : List Bool → List Bool} (hl : l ∈ FP) :
    (fun z => headPredWord (l z)) ∈ FP := by
  classical
  exact (headAllZero_FP hl).ite_mem_FP hl
    (headComplement_mem_FP (rippleMSB_mem_FP (headComplement_mem_FP hl)))

theorem headPredWord_exact (l : List Bool) :
    headPredWord l=Nat.toBits l.length (Nat.fromBits l-1) := by
  classical
  unfold headPredWord
  by_cases h0 : headAllZero l
  · have h := (headAllZero_value l).mp h0
    rw [ite_eq_left h0]
    have H : Nat.fromBits l-1 = Nat.fromBits l := by omega
    rw [H,Nat.toBits_fromBits]
  · rw [ite_eq_right h0]
    have hn : 0 < Nat.fromBits l := by
      exact Nat.pos_of_ne_zero (fun e => h0 ((headAllZero_value l).mpr e))
    have hc := headComplement_value l
    have hFit : Nat.fromBits (headComplement l)+1 < 2^l.length := by omega
    have hs := rippleMSB_value (headComplement l)
    simp only [headComplement_length] at hs
    rw [Nat.mod_eq_of_lt hFit] at hs
    have ht := headComplement_value (rippleMSB (headComplement l))
    simp only [rippleMSB_length,headComplement_length,hs] at ht
    have hv : Nat.fromBits (headComplement (rippleMSB (headComplement l))) =
      Nat.fromBits l - 1 := by omega
    apply Nat.fromBits_inj_of_length_eq
    · simp [Nat.length_toBits]
    · rw [hv,Nat.fromBits_toBits]
      have hh := Nat.fromBits_lt_pow_length l
      omega

noncomputable def nativeHeadMoveWord (old dir : List Bool) : List Bool :=
  if dir[0]?.getD false then old
  else if dir[1]?.getD false then rippleMSB old
  else headPredWord old

theorem nativeHeadMoveWord_mem_FP {old dir : List Bool → List Bool}
    (ho : old ∈ FP) (hd : dir ∈ FP) :
    (fun z => nativeHeadMoveWord (old z) (dir z)) ∈ FP :=
  (FPPred.getBit hd (UnaryFn.const 0)).ite_mem_FP ho
    ((FPPred.getBit hd (UnaryFn.const 1)).ite_mem_FP (rippleMSB_mem_FP ho)
      (headPredWord_mem_FP ho))

theorem nativeHeadMoveWord_exact (old : List Bool) (dir : Dir3) :
    nativeHeadMoveWord old dir.encode =
      Nat.toBits old.length (moveIndex (Nat.fromBits old) dir) := by
  cases dir
  · simpa [nativeHeadMoveWord,Dir3.encode,moveIndex] using headPredWord_exact old
  · simpa [nativeHeadMoveWord,Dir3.encode,moveIndex] using rippleMSB_exact old
  · simpa [nativeHeadMoveWord,Dir3.encode,moveIndex] using (Nat.toBits_fromBits old).symm


noncomputable def stepHeadLiteral (w d : Nat) (row act : List Bool) : List Bool :=
  nativeHeadMoveWord (slotSlice row (2+(d+2)*w) w) (slotSlice act (w+4+2*d) 2)

theorem stepHeadLiteral_mem_FP {W D : List Bool → Nat} {row act : List Bool → List Bool}
    (hw : UnaryFn W) (hd : UnaryFn D) (hr : row ∈ FP) (ha : act ∈ FP) :
    (fun z => stepHeadLiteral (W z) (D z) (row z) (act z)) ∈ FP :=
  nativeHeadMoveWord_mem_FP
    (slotSlice_mem_FP hr ((UnaryFn.const 2).add ((hd.add (UnaryFn.const 2)).mul hw)) hw)
    (slotSlice_mem_FP ha ((hw.add (UnaryFn.const 4)).add ((UnaryFn.const 2).mul hd))
      (UnaryFn.const 2))

/-- A new literal of the same old ABI: clock, state, three actual moved
heads, original retained addresses, then actual updated cell values. -/
noncomputable def stepSuccessorPieces (w k : Nat) (row act : List Bool) : List Bool :=
  stepTimeLiteral w row ++ act.take w ++
    stepHeadLiteral w 0 row act ++ stepHeadLiteral w 1 row act ++ stepHeadLiteral w 2 row act ++
    slotSlice row (2+5*w) (k*(w+1)) ++ stepCellListLiteral w k row act

theorem stepSuccessorPieces_mem_FP {W K : List Bool → Nat} {row act : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hr : row ∈ FP) (ha : act ∈ FP) :
    (fun z => stepSuccessorPieces (W z) (K z) (row z) (act z)) ∈ FP := by
  have t := stepTimeLiteral_mem_FP hw hr
  have s := take_mem_FP ha hw
  have i := stepHeadLiteral_mem_FP hw (UnaryFn.const 0) hr ha
  have w := stepHeadLiteral_mem_FP hw (UnaryFn.const 1) hr ha
  have o := stepHeadLiteral_mem_FP hw (UnaryFn.const 2) hr ha
  have a := slotSlice_mem_FP hr ((UnaryFn.const 2).add ((UnaryFn.const 5).mul hw))
    (hk.mul (hw.add (UnaryFn.const 1)))
  have c := stepCellListLiteral_mem_FP hw hk hr ha
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP t s) i) w) o) a) c

noncomputable def stepSuccessorLiteral (w k u : Nat) (desc input row : List Bool) : List Bool :=
  stepSuccessorPieces w k row (stepInterpretedActLiteral w k u desc input row)

theorem stepSuccessorLiteral_mem_FP {W K U : List Bool → Nat} {desc input row : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hu : UnaryFn U)
    (hd : desc ∈ FP) (hi : input ∈ FP) (hr : row ∈ FP) :
    (fun z => stepSuccessorLiteral (W z) (K z) (U z) (desc z) (input z) (row z)) ∈ FP :=
  stepSuccessorPieces_mem_FP hw hk hr (stepInterpretedActLiteral_mem_FP hw hk hu hd hi hr)

private theorem headFieldSlice (pre x suf : List Bool) (o n : Nat)
    (h : pre.length = o) (hx : x.length = n) : slotSlice (pre++x++suf) o n = x := by
  unfold slotSlice
  rw [List.append_assoc,List.drop_left' h,List.take_left' hx]

theorem stepSuccessorLiteral_exact {k w t : Nat} (D : TMDesc) (input row : List Bool)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hwu : D.w≤w) (wf : D.WF)
    (hs : decodeTrialBits w (nativeTrialDecodeState D) row = some (.closure t m a v)) :
    stepSuccessorLiteral w k D.w (encodeDesc D) input row =
      closureSuccessorPayload (k:=k) D input row w t m := by
  have len : row.length = trialBitLength k w := by
    by_contra h
    simp [decodeTrialBits,h] at hs
  obtain ⟨_,_,hi,hw,ho,_,hv⟩ := closure_decoded_original_fields _ row t m a v hs
  let I := (Tape.init (input.map Γ.ofBool)).cells
  let r := D.toTM.δ m.state (I m.inputHead) (fun _ => v (.inr false)) (v (.inr true))
  let act := stepInterpretedActLiteral w k D.w (encodeDesc D) input row
  let pre := Nat.toBits w r.1.val ++ (r.2.1 0).encode ++ r.2.2.1.encode
  let di := r.2.2.2.1.encode
  let dw := (r.2.2.2.2.1 0).encode
  let dout := r.2.2.2.2.2.encode
  have pact : act = pre++di++dw++dout := stepInterpretedActLiteral_exact _ _ _ _ _ _ hwu wf hs
  have plen : pre.length=w+4 := by simp [pre,Nat.length_toBits,Γw.length_encode]
  have xlen : di.length=2 := Dir3.length_encode _
  have ylen : dw.length=2 := Dir3.length_encode _
  have zlen : dout.length=2 := Dir3.length_encode _
  have e0 : (act.take w) = Nat.toBits w r.1.val := by
    rw [pact]
    simp only [pre,List.append_assoc,List.take_left' (Nat.length_toBits w r.1.val)]
  have ei : slotSlice act (w+4) 2 = di := by
    rw [pact]
    simpa only [List.append_assoc] using headFieldSlice pre di (dw++dout) _ _ plen xlen
  have ew : slotSlice act (w+6) 2 = dw := by
    rw [pact]
    simpa only [List.append_assoc] using headFieldSlice (pre++di) dw dout _ _
      (by simp [plen,xlen]) ylen
  have eo : slotSlice act (w+8) 2 = dout := by
    rw [pact]
    simpa only [List.append_assoc,List.append_nil] using headFieldSlice (pre++di++dw) dout [] _ _
      (by simp [plen,xlen,ylen]) zlen
  have oldLen (p : Nat) (hp : p+w ≤ row.length) :
      (slotSlice row p w).length=w := by
    simp only [slotSlice,List.length_take,List.length_drop]
    omega
  have hi' : 2+2*w+w≤row.length := by unfold trialBitLength at len; omega
  have hw' : 2+3*w+w≤row.length := by unfold trialBitLength at len; omega
  have ho' : 2+4*w+w≤row.length := by unfold trialBitLength at len; omega
  have oldI : stepHeadLiteral w 0 row act =
      Nat.toBits w (moveIndex m.inputHead r.2.2.2.1) := by
    unfold stepHeadLiteral
    simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero,ei,di,nativeHeadMoveWord_exact,
      oldLen _ hi']
    rw [hi]
    rfl
  have oldW : stepHeadLiteral w 1 row act =
      Nat.toBits w (moveIndex m.workHead (r.2.2.2.2.1 0)) := by
    change nativeHeadMoveWord (slotSlice row (2+3*w) w) (slotSlice act (w+6) 2) = _
    rw [ew]
    simp only [dw,nativeHeadMoveWord_exact,oldLen _ hw',hw]
    rfl
  have oldO : stepHeadLiteral w 2 row act =
      Nat.toBits w (moveIndex m.outHead r.2.2.2.2.2) := by
    change nativeHeadMoveWord (slotSlice row (2+4*w) w) (slotSlice act (w+8) 2) = _
    rw [eo]
    simp only [dout,nativeHeadMoveWord_exact,oldLen _ ho',ho]
    rfl
  change stepSuccessorPieces w k row act = _
  unfold stepSuccessorPieces
  rw [stepTimeLiteral_exact _ _ _ _ _ hs,e0,oldI,oldW,oldO]
  have hv' := stepCellListLiteral_exact D input row m a v hwu wf hs
  change stepCellListLiteral w k row act = _ at hv'
  rw [hv']
  unfold closureSuccessorPayload
  dsimp only
  have hn : (closureNextRecord (k:=k) D input row w m).1 =
      ⟨r.1, moveIndex m.inputHead r.2.2.2.1,
        moveIndex m.workHead (r.2.2.2.2.1 0),moveIndex m.outHead r.2.2.2.2.2⟩ := by
    simp only [closureNextRecord,nextMeta,hv,I,r]
  rw [hn]
  rfl


/-- On an actual active run inside the already-established native
radius, the efficient original successor has no fixed-width wrap. -/
theorem stepSuccessorLiteral_native_no_truncation {k : Nat} (D : TMDesc)
    (input row : List Bool) (B deadline t : Nat)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (entry now next : Cfg 1 D.toTM.Q) (wf : D.WF)
    (hentry : metaAtMost B (viewMeta entry))
    (reach : D.toTM.reachesIn t entry now) (active : t<deadline)
    (hdec : decodeTrialBits (nativeTrialWidth D B deadline)
      (nativeTrialDecodeState D) row = some (.closure t m a v))
    (step : D.toTM.step now = some next)
    (hi : now.input.cells = (Tape.init (input.map Γ.ofBool)).cells)
    (hm : m = viewMeta now)
    (hold : ∀ i, v i = viewCell now (extendAddr m a i)) :
    let w := nativeTrialWidth D B deadline
    let z := stepSuccessorLiteral w k D.w (encodeDesc D) input row
    readNatField z 0 w=t+1 ∧
      nativeTrialDecodeState D (readNatField z w w)=some next.state ∧
      readNatField z (2*w) w=next.input.head ∧
      readNatField z (3*w) w=(next.work 0).head ∧
      readNatField z (4*w) w=next.output.head := by
  dsimp only
  have hwu : D.w ≤ nativeTrialWidth D B deadline :=
    (Nat.le_succ D.w).trans (le_max_left _ _)
  rw [stepSuccessorLiteral_exact D input row m a v hwu wf hdec]
  exact closure_successor_literal_no_truncation D input row B deadline t m a v entry now next
    hentry reach active hdec step hi hm hold

#print axioms headPredWord_mem_FP
#print axioms headPredWord_exact
#print axioms nativeHeadMoveWord_mem_FP
#print axioms nativeHeadMoveWord_exact
#print axioms stepSuccessorLiteral_mem_FP
#print axioms stepSuccessorLiteral_exact
#print axioms stepSuccessorLiteral_native_no_truncation
end PNPBlueprint.FixedAlternation.NativeSafety
