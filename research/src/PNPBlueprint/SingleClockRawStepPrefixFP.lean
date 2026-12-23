import PNPBlueprint.SingleClockStepOriginalArmFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

/-- Header state width is unary; state *value* is never expanded into unary.
   The extra possible native state has index exactly 2^u. -/
def rawStepStateOK (w u : Nat) (row : List Bool) : Prop :=
  w ≤ u ∨ ¬ nativeBinaryLess
    (leftPad w (true :: List.replicate u false)) (slotSlice row (2+w) w)

theorem rawStepStateOK_FP {W U : List Bool → Nat} {row : List Bool → List Bool}
    (hw : UnaryFn W) (hu : UnaryFn U) (hr : row ∈ FP) :
    FPPred (fun z => rawStepStateOK (W z) (U z) (row z)) := by
  have hb := mem_FP_comp (hu.replicate_mem_FP false) (Cobham.cons_mem_FP true)
  exact (FPPred.le hw hu).or (nativeBinaryLess_FP (leftPad_mem_FP hw hb)
    (slotSlice_mem_FP hr ((UnaryFn.const 2).add hw) hw)).not

private theorem zerosVal (n : Nat) : Nat.fromBits (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,Nat.fromBits,ih]

theorem rawStepStateOK_exact (w u : Nat) (row : List Bool) (hlen : 2+w+w ≤ row.length) :
    rawStepStateOK w u row ↔ Nat.fromBits (slotSlice row (2+w) w) < 2^u+1 := by
  let q := slotSlice row (2+w) w
  have hq : q.length = w := by
    simp [q,slotSlice,List.length_take,List.length_drop,Nat.min_eq_left (by omega : w ≤ row.length-(2+w))]
  change (w ≤ u ∨ ¬ nativeBinaryLess _ q) ↔ _
  by_cases h : w ≤ u
  · have hb := Nat.fromBits_lt_pow_length q
    rw [hq] at hb
    have hp : 2^w ≤ 2^u := Nat.pow_le_pow_right (by decide) h
    simp only [h,true_or,true_iff]
    exact Nat.lt_succ_of_le ((Nat.le_of_lt hb).trans hp)
  · have hfit : (true :: List.replicate u false).length ≤ w := by simp; omega
    have hv : Nat.fromBits (true :: List.replicate u false) = 2^u := by
      simp [Nat.fromBits,zerosVal]
    have hval : 2^u < 2^w := Nat.pow_lt_pow_right (by decide) (Nat.lt_of_not_ge h)
    rw [nativeBinaryLess_exact,leftPad_toBits _ hfit,hv,Nat.length_toBits,
      Nat.fromBits_toBits hval,hq]
    simp only [h,false_or,true_and,not_lt,Nat.lt_succ_iff, q]

/-- Recognize exactly the closure constructor of the original trial decoder.
There are no decoder-side address, clock or symbol rejections: address and
clock bounds belong to the active arm, and all two-bit symbols decode. -/
def rawStepTagOK (w k u : Nat) (row : List Bool) : Prop :=
  row.length = trialBitLength k w ∧
  slotSlice row 0 2 = [false,true] ∧ rawStepStateOK w u row

theorem rawStepTagOK_FP {W K U : List Bool → Nat} {row : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hu : UnaryFn U) (hr : row ∈ FP) :
    FPPred (fun z => rawStepTagOK (W z) (K z) (U z) (row z)) := by
  have hsize : UnaryFn (fun z => trialBitLength (K z) (W z)) :=
    (((UnaryFn.const 2).add ((UnaryFn.const 5).mul hw)).add
      (hk.mul (hw.add (UnaryFn.const 1)))).add ((UnaryFn.const 2).mul (hk.add (UnaryFn.const 2)))
  exact (FPPred.eq (UnaryFn.length hr) hsize).and
    ((nativeStepWordEq_FP (slotSlice_mem_FP hr (UnaryFn.const 0) (UnaryFn.const 2))
      (constFn_mem_FP [false,true])).and (rawStepStateOK_FP hw hu hr))

theorem rawStepTagOK_exact (D : TMDesc) (w k : Nat) (row : List Bool) :
    rawStepTagOK w k D.w row ↔
      ∃ t m a v, decodeTrialBits (k:=k) w (nativeTrialDecodeState D) row = some (.closure t m a v) := by
  by_cases hl : row.length = trialBitLength k w
  · have hle : 2+w+w ≤ row.length := by unfold trialBitLength at hl; omega
    have hs := rawStepStateOK_exact w D.w row hle
    have htaglen : (slotSlice row 0 2).length = [false,true].length := by
      simp [slotSlice,List.length_take,Nat.min_eq_left (by omega : 2 ≤ row.length)]
    have htag : slotSlice row 0 2 = [false,true] ↔ Nat.fromBits (slotSlice row 0 2) = 1 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h
        apply Nat.fromBits_inj_of_length_eq htaglen
        exact h
    simp only [rawStepTagOK,hl,htag,hs,true_and,decodeTrialBits,ne_eq,not_true_eq_false,ite_false]
    rw [show Nat.fromBits (slotSlice row 0 2) = readNatField row 0 2 from rfl,
      show Nat.fromBits (slotSlice row (2+w) w) = readNatField row (2+w) w from rfl]
    split
    · rename_i he
      simp [he]
    · rename_i he
      by_cases h : readNatField row (2+w) w < 2^D.w+1 <;> simp [he,nativeTrialDecodeState,h,Option.bind]
    · rename_i he
      by_cases h : readNatField row (2+w) w < 2^D.w+1 <;> simp [he,nativeTrialDecodeState,h,Option.bind]
    · rename_i he0 he1 he2
      constructor
      · rintro ⟨h,_⟩; exact (he1 h).elim
      · rintro ⟨t,m,a,v,h⟩; contradiction
  · simp [rawStepTagOK,hl,decodeTrialBits]

/-- The projection of the original checker to its STEP contribution; other
tags (including valid INITIAL/FORBID) do not veto this component. -/
noncomputable def rawStepComponent (w k u : Nat)
    (code desc deadline input row : List Bool) : List Bool :=
  @ite _ (rawStepTagOK w k u row) (Classical.propDecidable _)
    (stepOriginalFieldsCall w k u code desc deadline input row) [true]

theorem rawStepComponent_mem_FP {W K U : List Bool → Nat}
    {code desc deadline input row : List Bool → List Bool} (hw : UnaryFn W) (hk : UnaryFn K)
    (hu : UnaryFn U) (hc : code ∈ FP) (hx : desc ∈ FP) (hd : deadline ∈ FP)
    (hi : input ∈ FP) (hr : row ∈ FP) :
    (fun z => rawStepComponent (W z) (K z) (U z) (code z)
      (desc z) (deadline z) (input z) (row z)) ∈ FP := by
  classical
  refine mem_FP_of_eq ((rawStepTagOK_FP hw hk hu hr).ite_mem_FP
    (stepOriginalFieldsCall_mem_FP hw hk hu hc hx hd hi hr) (constFn_mem_FP [true])) ?_
  intro z
  unfold rawStepComponent
  by_cases h : rawStepTagOK (W z) (K z) (U z) (row z) <;> simp [h]

theorem rawStepComponent_exact (D : TMDesc) (w k d : Nat) (row : List Bool)
    (code : RawCircuit) (junk : List Bool) (hwu : D.w ≤ w) (wf : D.WF) (hd : d < 2^w) :
    rawStepComponent w k D.w code.encode (encodeDesc D) (Nat.toBits w d)
      (encodeDesc D ++ junk) row =
      match decodeTrialBits (k:=k) w (nativeTrialDecodeState D) row with
      | some (.closure t m _ _) => [closureGuardedRawCircuit (k:=k) D
          (encodeDesc D ++ junk) row w d t m code]
      | _ => [true] := by
  classical
  unfold rawStepComponent
  by_cases h : rawStepTagOK w k D.w row
  · obtain ⟨t,m,a,v,hs⟩ := (rawStepTagOK_exact D w k row).mp h
    rw [if_pos h,hs]
    exact stepOriginalFieldsCall_exact D d (encodeDesc D ++ junk) row m a v code hwu wf hd hs
  · rw [if_neg h]
    cases hs : decodeTrialBits (k:=k) w (nativeTrialDecodeState D) row with
    | none => rfl
    | some trial =>
      cases trial with
      | initial => rfl
      | closure t m a v => exact False.elim (h ((rawStepTagOK_exact D w k row).mpr ⟨t,m,a,v,hs⟩))
      | forbid => rfl

/-- The actual first bit of the ith symbol; the native alphabet has
first bit zero on data and one on its separator. -/
def stepPrefixProbe (z : List Bool) : List Bool :=
  [(pairFst z)[2*(pairSnd z).length]?.getD false].filter id

theorem stepPrefixProbe_mem_FP : stepPrefixProbe ∈ FP := by
  have h := FPPred.getBit pairFst_mem_FP ((UnaryFn.const 2).mul (UnaryFn.length pairSnd_mem_FP))
  refine mem_FP_of_eq (h.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [])) ?_
  intro z
  unfold stepPrefixProbe
  cases e : (pairFst z)[2*(pairSnd z).length]?.getD false <;> simp [e]

def rawStepPrefixWidth (desc : List Bool) : Nat :=
  (findFirst stepPrefixProbe (pair (List.replicate desc.length true) desc)).length

theorem rawStepPrefixWidth_unary {desc : List Bool → List Bool} (hx : desc ∈ FP) :
    UnaryFn (fun z => rawStepPrefixWidth (desc z)) :=
  UnaryFn.length (mem_FP_comp (Cobham.pairFn_mem_FP (UnaryFn.length hx).mem_FP hx)
    (findFirst_mem_FP stepPrefixProbe_mem_FP))

private theorem stepPrefix_bit (bs : List Bool) (tail : List Bool) (i : Nat)
    (hi : i ≤ bs.length) :
    (((bitsToSyms bs).flatMap Γw.encode) ++ true :: false :: tail)[2*i]?.getD false
      = decide (i = bs.length) := by
  induction bs generalizing i with
  | nil =>
    have hh : i=0 := by simpa using hi
    subst i
    rfl
  | cons b bs ih =>
    have hb : (bitsToSyms (b::bs)).flatMap Γw.encode =
        false::b::(bitsToSyms bs).flatMap Γw.encode := by cases b <;> rfl
    rw [hb]
    cases i with
    | zero => simp
    | succ i =>
      rw [show 2*(i+1)=2*i+1+1 by omega]
      simpa only [List.cons_append,List.getElem?_cons_succ,List.length_cons,Nat.add_one_inj]
        using ih i (by simpa using hi)

theorem rawStepPrefixWidth_exact (D : TMDesc) (junk : List Bool) :
    rawStepPrefixWidth (encodeDesc D ++ junk) = D.w := by
  let x := encodeDesc D ++ junk
  obtain ⟨tail,hx⟩ : ∃ tail, x =
      ((bitsToSyms (Nat.toBits D.w D.qstart)).flatMap Γw.encode) ++ true :: false :: tail := by
    unfold x encodeDesc TMDesc.syms
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil]
    refine ⟨((bitsToSyms (Nat.toBits D.w D.qhalt)).flatMap Γw.encode) ++ [true,false] ++
      ((D.entries.flatMap (fun e => e.syms D.w ++ [Γw.blank])).flatMap Γw.encode) ++
      [true,false] ++ junk,?_⟩
    simp [Γw.encode,List.append_assoc]
  have hxLen : D.w < x.length := by
    have hh : ((bitsToSyms (Nat.toBits D.w D.qstart)).flatMap Γw.encode).length = 2*D.w := by
      have calcLen (ss : List Γw) : (ss.flatMap Γw.encode).length = 2*ss.length := by
        induction ss with
        | nil => simp
        | cons h t ih => simp [List.flatMap_cons,Γw.length_encode,ih]; omega
      rw [calcLen]
      simp [bitsToSyms,Nat.length_toBits]
    rw [hx,List.length_append,hh]
    simp only [List.length_cons]
    omega
  have hb (i : Nat) (hi : i ≤ D.w) :
      x[2*i]?.getD false = decide (i=D.w) := by
    rw [hx]
    simpa [Nat.length_toBits] using stepPrefix_bit (Nat.toBits D.w D.qstart) tail i (by simpa only [Nat.length_toBits] using hi)
  have hp (i : Nat) (hi : i ≤ D.w) :
      (stepPrefixProbe (pair x (List.replicate i true))).length =
        if i=D.w then 1 else 0 := by
    simp only [stepPrefixProbe,pairFst_pair,pairSnd_pair,List.length_replicate,hb i hi]
    by_cases h : i=D.w <;> simp [h]
  show (findFirst stepPrefixProbe (pair (List.replicate x.length true) x)).length = D.w
  exact length_findFirst_eq hxLen (by simp [hp]) (fun i hi => by simp [hp i hi.le,Nat.ne_of_lt hi])

/-- No separate state-width input: read its separator on the actual input
word. The descriptor and the paid row width are the original carried fields. -/
noncomputable def rawStepPrefixComponent (w k : Nat)
    (code desc deadline input row : List Bool) : List Bool :=
  rawStepComponent w k (rawStepPrefixWidth input) code desc deadline input row

theorem rawStepPrefixComponent_mem_FP {W K : List Bool → Nat}
    {code desc deadline input row : List Bool → List Bool} (hw : UnaryFn W) (hk : UnaryFn K)
    (hc : code ∈ FP) (hx : desc ∈ FP) (hd : deadline ∈ FP) (hi : input ∈ FP) (hr : row ∈ FP) :
    (fun z => rawStepPrefixComponent (W z) (K z)
      (code z) (desc z) (deadline z) (input z) (row z)) ∈ FP :=
  rawStepComponent_mem_FP hw hk (rawStepPrefixWidth_unary hi) hc hx hd hi hr

theorem rawStepPrefixComponent_exact (D : TMDesc) (w k d : Nat) (row : List Bool)
    (code : RawCircuit) (junk : List Bool) (hwu : D.w ≤ w) (wf : D.WF) (hd : d < 2^w) :
    rawStepPrefixComponent w k code.encode (encodeDesc D) (Nat.toBits w d)
      (encodeDesc D ++ junk) row =
      match decodeTrialBits (k:=k) w (nativeTrialDecodeState D) row with
      | some (.closure t m _ _) => [closureGuardedRawCircuit (k:=k) D
          (encodeDesc D ++ junk) row w d t m code]
      | _ => [true] := by
  unfold rawStepPrefixComponent
  rw [rawStepPrefixWidth_exact D junk]
  exact rawStepComponent_exact D w k d row code junk hwu wf hd

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawStepTagOK_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawStepTagOK_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawStepComponent_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawStepComponent_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawStepPrefixWidth_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawStepPrefixWidth_unary
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawStepPrefixComponent_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawStepPrefixComponent_exact
