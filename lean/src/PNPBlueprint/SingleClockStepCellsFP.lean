import PNPBlueprint.SingleClockStepInterpretedActFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

private theorem stepCellWordEq {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred (fun z => a z = b z) := by
  have hl := FPPred.eq (UnaryFn.length ha) (UnaryFn.length hb)
  have hi := FPPred.getBit (mem_FP_comp pairFst_mem_FP ha) UnaryFn.index
  have hj := FPPred.getBit (mem_FP_comp pairFst_mem_FP hb) UnaryFn.index
  have he : FPPred (fun z => (a (pairFst z))[(pairSnd z).length]?.getD false =
      (b (pairFst z))[(pairSnd z).length]?.getD false) := by
    apply ((hi.and hj).or (hi.not.and hj.not)).of_iff
    intro z
    dsimp
    cases (a (pairFst z))[(pairSnd z).length]?.getD false <;>
      cases (b (pairFst z))[(pairSnd z).length]?.getD false <;> decide
  apply (hl.and (he.forall_lt (UnaryFn.length ha))).of_iff
  intro z
  constructor
  · rintro ⟨hL,h⟩
    apply List.ext_get hL
    intro i hi hj
    have he := h i hi
    change (a z)[i] = (b z)[i]
    simpa only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using he
  · intro h
    exact ⟨congrArg List.length h,fun i hi => by simp [h]⟩

/-- Match a genuine old address to a genuine same-tape head, but never
write through the structural zero marker. No new mask is supplied. -/
def stepCellLiteral (w k i : Nat) (row act : List Bool) : List Bool :=
  let a := physicalKeepAddrBits w k row i
  let aw := physicalKeepAddrBits w k row k
  let ao := physicalKeepAddrBits w k row (k+1)
  if a=aw ∧ aw ≠ false::Nat.toBits w 0 then slotSlice act w 2
  else if a=ao ∧ ao ≠ true::Nat.toBits w 0 then slotSlice act (w+2) 2
  else physicalKeepValueBits w k row i

theorem stepCellLiteral_mem_FP {W K I : List Bool → ℕ} {row act : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hi : UnaryFn I) (hr : row ∈ FP) (ha : act ∈ FP) :
    (fun z => stepCellLiteral (W z) (K z) (I z) (row z) (act z)) ∈ FP := by
  have a := physicalKeepAddrBits_mem_FP hw hk hi hr
  have aw := physicalKeepAddrBits_mem_FP hw hk hk hr
  have ao := physicalKeepAddrBits_mem_FP hw hk (hk.add (UnaryFn.const 1)) hr
  have zf := fixedNatBits_mem_FP hw (UnaryFn.const 0)
  have wz := mem_FP_comp zf (Cobham.cons_mem_FP false)
  have oz := mem_FP_comp zf (Cobham.cons_mem_FP true)
  have mw := (stepCellWordEq a aw).and (stepCellWordEq aw wz).not
  have mo := (stepCellWordEq a ao).and (stepCellWordEq ao oz).not
  exact mw.ite_mem_FP (slotSlice_mem_FP ha hw (UnaryFn.const 2))
    (mo.ite_mem_FP (slotSlice_mem_FP ha (hw.add (UnaryFn.const 2)) (UnaryFn.const 2))
      (physicalKeepValueBits_mem_FP hw hk hi hr))

private def addrValue (a : Writable) : Nat := match a with
  | .work h => h
  | .out h => h

private theorem addrWord_inj (w : Nat) (x y : Writable)
    (hx : addrValue x < 2^w) (hy : addrValue y < 2^w) :
    keepAddressBits w x=keepAddressBits w y ↔ x=y := by
  constructor
  · intro h
    cases x <;> cases y <;> simp only [keepAddressBits,List.cons.injEq] at h
    · simp only [addrValue] at hx hy
      congr 1
      have q := congrArg Nat.fromBits h.2
      simpa only [Nat.fromBits_toBits hx,Nat.fromBits_toBits hy] using q
    · cases h.1
    · cases h.1
    · simp only [addrValue] at hx hy
      congr 1
      have q := congrArg Nat.fromBits h.2
      simpa only [Nat.fromBits_toBits hx,Nat.fromBits_toBits hy] using q
  · exact congrArg (keepAddressBits w)

private theorem step_addrValue_bound {k : Nat} (w : Nat) (row : List Bool)
    (s : Fin k ⊕ Bool) : addrValue (keepOldAddr w row s) < 2^w := by
  have hf (o : Nat) : readNatField row o w < 2^w := by
    unfold readNatField
    exact (Nat.fromBits_lt_pow_length _).trans_le
      (Nat.pow_le_pow_right (by decide) (by simp [List.length_take]))
  cases s with
  | inr b => cases b <;> exact hf _
  | inl i =>
    let o := 2+5*w+i.val*(w+1)
    cases h : row[o]?.getD false <;>
      simpa [addrValue,keepOldAddr,initialAddr,o,h] using hf (o+1)

private theorem stepFieldSlice (pre x suf : List Bool) (o n : Nat)
    (h : pre.length = o) (hx : x.length = n) :
    slotSlice (pre++x++suf) o n = x := by
  unfold slotSlice
  rw [List.append_assoc,List.drop_left' h,List.take_left' hx]

/-- The computed bits equal this very original retained cell after the
actual native transition, including unchanged writes and the start cell. -/
theorem stepCellLiteral_exact {k w t : Nat} (D : TMDesc) (input row : List Bool)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hwu : D.w≤w) (wf : D.WF)
    (hs : decodeTrialBits w (nativeTrialDecodeState D) row = some (.closure t m a v))
    (i : Fin k) :
    let I := (Tape.init (input.map Γ.ofBool)).cells
    let act := stepInterpretedActLiteral w k D.w (encodeDesc D) input row
    stepCellLiteral w k i.val row act =
      initialValueBits (nextCell D.toTM I m (v (.inr false)) (v (.inr true)) (a i) (v (.inl i))) := by
  dsimp only
  have hlen : row.length = trialBitLength k w := by
    by_contra h
    simp [decodeTrialBits,h] at hs
  let p : Fin (k+2) := ⟨k,by omega⟩
  let q : Fin (k+2) := ⟨k+1,by omega⟩
  let j : Fin (k+2) := ⟨i.val,by omega⟩
  have hp : slot p = (.inr false : Fin k ⊕ Bool) := by simp [slot,p]
  have hq : slot q = (.inr true : Fin k ⊕ Bool) := by simp [slot,q]
  have hj : slot j = (.inl i : Fin k ⊕ Bool) := by simp [slot,j,i.isLt]
  have hP := physicalKeepAddrBits_exact w row hlen p
  have hQ := physicalKeepAddrBits_exact w row hlen q
  have hA := physicalKeepAddrBits_exact w row hlen j
  have hV := physicalKeepValueBits_exact w row hlen j
  change physicalKeepAddrBits w k row k = _ at hP
  change physicalKeepAddrBits w k row (k+1) = _ at hQ
  change physicalKeepAddrBits w k row i.val = _ at hA
  change physicalKeepValueBits w k row i.val = _ at hV
  obtain ⟨ha,hv⟩ := keepOldAddr_exact D w t row m a v hs
  rw [hp,ha] at hP
  rw [hq,ha] at hQ
  rw [hj,ha] at hA
  rw [hj,hv] at hV
  have bwa : addrValue (Writable.work m.workHead) < 2^w := by
    have h := step_addrValue_bound (k:=k) w row (.inr false)
    rw [ha] at h
    exact h
  have boa : addrValue (Writable.out m.outHead) < 2^w := by
    have h := step_addrValue_bound (k:=k) w row (.inr true)
    rw [ha] at h
    exact h
  have bai : addrValue (a i) < 2^w := by
    have h := step_addrValue_bound w row (.inl i)
    rw [ha] at h
    exact h
  let I := (Tape.init (input.map Γ.ofBool)).cells
  let r := D.toTM.δ m.state (I m.inputHead) (fun _ => v (.inr false)) (v (.inr true))
  let act := stepInterpretedActLiteral w k D.w (encodeDesc D) input row
  have he : act = Nat.toBits w r.1.val ++ (r.2.1 0).encode ++ r.2.2.1.encode ++
      r.2.2.2.1.encode ++ (r.2.2.2.2.1 0).encode ++ r.2.2.2.2.2.encode :=
    stepInterpretedActLiteral_exact _ _ _ _ _ _ hwu wf hs
  have hwriteW : slotSlice act w 2 = (r.2.1 0).encode := by
    rw [he]
    simpa only [List.append_assoc] using stepFieldSlice (Nat.toBits w r.1.val)
      (r.2.1 0).encode (r.2.2.1.encode++r.2.2.2.1.encode++
        (r.2.2.2.2.1 0).encode++r.2.2.2.2.2.encode) w 2
        (Nat.length_toBits _ _) (Γw.length_encode _)
  have hwriteO : slotSlice act (w+2) 2 = r.2.2.1.encode := by
    rw [he]
    simpa only [List.append_assoc] using stepFieldSlice
      (Nat.toBits w r.1.val++(r.2.1 0).encode) r.2.2.1.encode
      (r.2.2.2.1.encode++(r.2.2.2.2.1 0).encode++r.2.2.2.2.2.encode) (w+2) 2
        (by simp [Nat.length_toBits,Γw.length_encode]) (Γw.length_encode _)
  have hw0 : keepAddressBits w (Writable.work m.workHead) ≠ false::Nat.toBits w 0 ↔
      m.workHead ≠ 0 := by
    change (¬ keepAddressBits w (.work m.workHead) = keepAddressBits w (.work 0)) ↔ _
    rw [addrWord_inj _ _ _ bwa (Nat.two_pow_pos _)]
    simp
  have ho0 : keepAddressBits w (Writable.out m.outHead) ≠ true::Nat.toBits w 0 ↔
      m.outHead ≠ 0 := by
    change (¬ keepAddressBits w (.out m.outHead) = keepAddressBits w (.out 0)) ↔ _
    rw [addrWord_inj _ _ _ boa (Nat.two_pow_pos _)]
    simp
  have eqEncode (a : Γw) : a.encode = initialValueBits a.toΓ := by cases a <;> rfl
  change stepCellLiteral w k i.val row act = initialValueBits (nextCell D.toTM I m _ _ _ _)
  unfold stepCellLiteral
  simp only [hP,hQ,hA,hV,extendAddr,hwriteW,hwriteO,
    addrWord_inj _ _ _ bai bwa,addrWord_inj _ _ _ bai boa,hw0,ho0]
  cases h : a i <;> simp [h, nextCell, r, eqEncode, and_comm] <;> split <;> simp_all

def stepCellListLiteral (w k : Nat) (row act : List Bool) : List Bool :=
  (List.range k).flatMap (fun i => stepCellLiteral w k i row act)

theorem stepCellListLiteral_mem_FP {W K : List Bool → Nat} {row act : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hr : row ∈ FP) (ha : act ∈ FP) :
    (fun z => stepCellListLiteral (W z) (K z) (row z) (act z)) ∈ FP := by
  have h := stepCellLiteral_mem_FP hw.lift hk.lift UnaryFn.index
    (mem_FP_comp pairFst_mem_FP hr) (mem_FP_comp pairFst_mem_FP ha)
  have hh := flatMap_range_mem_FP h hk.mem_FP
  simpa only [stepCellListLiteral,List.length_replicate,Function.comp_apply,pairFst_pair,pairSnd_pair]
    using hh


private theorem stepFlatOfFn {A : Type} (k : Nat) (F : Nat → List A) :
    (List.range k).flatMap F = (List.ofFn fun i : Fin k => F i.val).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.ofFn_succ',List.concat_eq_append,List.flatten_append,ih]
    simp

theorem stepCellListLiteral_exact {k w t : Nat} (D : TMDesc) (input row : List Bool)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hwu : D.w≤w) (wf : D.WF)
    (hs : decodeTrialBits w (nativeTrialDecodeState D) row = some (.closure t m a v)) :
    stepCellListLiteral w k row (stepInterpretedActLiteral w k D.w (encodeDesc D) input row) =
      (List.ofFn fun i : Fin k => initialValueBits
        (((closureNextRecord (k:=k) D input row w m).2 i).1)).flatten := by
  obtain ⟨_,_,_,_,_,hA,hV⟩ := closure_decoded_original_fields _ row t m a v hs
  unfold stepCellListLiteral
  rw [stepFlatOfFn]
  simp only [stepCellLiteral_exact D input row m a v hwu wf hs, closureNextRecord, ← hA, ← hV]

#print axioms stepCellLiteral_mem_FP
#print axioms stepCellLiteral_exact
#print axioms stepCellListLiteral_mem_FP
#print axioms stepCellListLiteral_exact
end PNPBlueprint.FixedAlternation.NativeSafety
