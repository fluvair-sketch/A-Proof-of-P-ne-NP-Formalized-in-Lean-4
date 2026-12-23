import PNPBlueprint.SingleClockStepTimeReadFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

def nativeEntryStart (u i : Nat) : Nat := 2*(2*u+2+i*(2*u+17))
def nativeEntrySlot (u i : Nat) (desc : List Bool) : List Bool :=
  slotSlice desc (nativeEntryStart u i) (2*(2*u+16))

theorem nativeEntrySlot_mem_FP {U I : List Bool → Nat} {desc : List Bool → List Bool}
    (hU : UnaryFn U) (hI : UnaryFn I) (hd : desc ∈ FP) :
    (fun z => nativeEntrySlot (U z) (I z) (desc z)) ∈ FP := by
  let two := UnaryFn.const 2
  let a := two.mul hU
  exact slotSlice_mem_FP hd
    (two.mul ((a.add two).add (hI.mul (a.add (UnaryFn.const 17)))))
    (two.mul (a.add (UnaryFn.const 16)))

private theorem fixedEncodeLength (xs : List Γw) :
    (xs.flatMap Γw.encode).length = 2*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp [List.flatMap_cons,Γw.length_encode,ih]
    omega

private theorem fixedBlocksEncodeLength (u : Nat) (xs : List DescEntry) :
    ((xs.flatMap (fun e => e.syms u ++ [Γw.blank])).flatMap Γw.encode).length =
      2*(xs.length*(2*u+17)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.flatMap_append,List.length_append,
      fixedEncodeLength, List.length_append, DescEntry.syms_length,ih]
    simp only [List.length_nil,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The exact raw entry bytes at their original literal offset.
This works on the canonical original descriptor, without receiving a
copy of table entries as a separate input. -/
theorem nativeEntrySlot_exact (d : TMDesc) (i : Nat) (hi : i < d.entries.length) :
    nativeEntrySlot d.w i (encodeDesc d) = (d.entries[i].syms d.w).flatMap Γw.encode := by
  let hd := bitsToSyms (Nat.toBits d.w d.qstart) ++ [Γw.blank] ++
    bitsToSyms (Nat.toBits d.w d.qhalt) ++ [Γw.blank]
  let pre := (hd ++ (d.entries.take i).flatMap (fun e => e.syms d.w ++ [Γw.blank])).flatMap Γw.encode
  let x := (d.entries[i].syms d.w).flatMap Γw.encode
  let suf := ([Γw.blank] ++ ((d.entries.drop (i+1)).flatMap
    (fun e => e.syms d.w ++ [Γw.blank])) ++ [Γw.blank]).flatMap Γw.encode
  have hs : encodeDesc d = pre++x++suf := by
    unfold encodeDesc TMDesc.syms pre x suf hd
    conv => lhs; rw [← List.take_append_drop i d.entries, List.drop_eq_getElem_cons hi]
    simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have hp : pre.length = nativeEntryStart d.w i := by
    unfold pre hd nativeEntryStart
    rw [List.flatMap_append,List.length_append,fixedEncodeLength,fixedBlocksEncodeLength]
    simp [Nat.length_toBits, List.length_take,Nat.min_eq_left (Nat.le_of_lt hi)]
    omega
  have hx : x.length = 2*(2*d.w+16) := by
    rw [fixedEncodeLength,DescEntry.syms_length]
  unfold nativeEntrySlot slotSlice
  rw [hs,← hp,List.append_assoc,List.drop_left,← hx,List.take_left]

def descBitPlane (l : List Bool) (n : Nat) : List Bool :=
  (List.range n).flatMap (fun j => [l[2*j+1]?.getD false])

theorem descBitPlane_mem_FP {N : List Bool → Nat} {t : List Bool → List Bool}
    (hn : UnaryFn N) (ht : t ∈ FP) : (fun z => descBitPlane (t z) (N z)) ∈ FP := by
  have h := getBit_mem_FP (mem_FP_comp pairFst_mem_FP ht)
    (((UnaryFn.const 2).mul UnaryFn.index).add (UnaryFn.const 1))
  have hf := flatMap_range_mem_FP h hn.mem_FP
  simpa only [descBitPlane,Function.comp_apply,List.length_replicate,pairFst_pair,pairSnd_pair] using hf

private theorem secondBit_recover (s : List Bool) (i : Nat) :
    ((bitsToSyms s).flatMap Γw.encode)[2*i+1]? = s[i]? := by
  induction s generalizing i with
  | nil => simp [bitsToSyms]
  | cons b s ih =>
    have hs : (bitsToSyms (b::s)).flatMap Γw.encode =
        false::b::(bitsToSyms s).flatMap Γw.encode := by
      cases b <;> rfl
    rw [hs]
    cases i with
    | zero => rfl
    | succ j =>
      rw [show 2*(j+1)+1=(2*j+1)+1+1 by omega]
      simp only [List.getElem?_cons_succ,ih]

private theorem flatGet_default (s : List Bool) :
    (List.range s.length).flatMap (fun i => [s[i]?.getD false]) = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [List.getElem?_cons_zero,Option.getD_some,Function.comp_apply,
      List.getElem?_cons_succ,List.singleton_append,ih]

theorem descBitPlane_encode (s : List Bool) :
    descBitPlane ((bitsToSyms s).flatMap Γw.encode) s.length = s := by
  simp [descBitPlane, secondBit_recover,flatGet_default]

def nativeEntryLiteral (u i : Nat) (desc : List Bool) : List Bool :=
  descBitPlane (nativeEntrySlot u i desc) (2*u+16)

theorem nativeEntryLiteral_mem_FP {U I : List Bool → Nat} {desc : List Bool → List Bool}
    (hU : UnaryFn U) (hI : UnaryFn I) (hd : desc ∈ FP) :
    (fun z => nativeEntryLiteral (U z) (I z) (desc z)) ∈ FP :=
  descBitPlane_mem_FP (((UnaryFn.const 2).mul hU).add (UnaryFn.const 16))
    (nativeEntrySlot_mem_FP hU hI hd)

def nativeEntryKey (u i : Nat) (desc : List Bool) := (nativeEntryLiteral u i desc).take (u+6)
def nativeEntryOutput (u i : Nat) (desc : List Bool) := (nativeEntryLiteral u i desc).drop (u+6)

theorem nativeEntryKey_mem_FP {U I : List Bool → Nat} {desc : List Bool → List Bool}
    (hU : UnaryFn U) (hI : UnaryFn I) (hd : desc ∈ FP) :
    (fun z => nativeEntryKey (U z) (I z) (desc z)) ∈ FP :=
  take_mem_FP (nativeEntryLiteral_mem_FP hU hI hd) (hU.add (UnaryFn.const 6))

theorem nativeEntryOutput_mem_FP {U I : List Bool → Nat} {desc : List Bool → List Bool}
    (hU : UnaryFn U) (hI : UnaryFn I) (hd : desc ∈ FP) :
    (fun z => nativeEntryOutput (U z) (I z) (desc z)) ∈ FP :=
  drop_mem_FP (nativeEntryLiteral_mem_FP hU hI hd) (hU.add (UnaryFn.const 6))

def descEntryKeyBits (u : Nat) (e : DescEntry) :=
  Nat.toBits u e.q ++ e.si.encode ++ e.sw.encode ++ e.so.encode
def descActBits (u : Nat) (a : DescAct) :=
  Nat.toBits u a.q' ++ a.ww.encode ++ a.wo.encode ++ a.di.encode ++ a.dw.encode ++ a.dOut.encode

theorem nativeEntryLiteral_exact (d : TMDesc) (i : Nat) (hi : i < d.entries.length) :
    nativeEntryLiteral d.w i (encodeDesc d) =
      descEntryKeyBits d.w d.entries[i] ++ descActBits d.w d.entries[i].act := by
  let e := d.entries[i]
  have hh : (descEntryKeyBits d.w e ++ descActBits d.w e.act).length = 2*d.w+16 := by
    simp [descEntryKeyBits,descActBits,Nat.length_toBits,Γ.length_encode,
      Γw.length_encode,Dir3.length_encode]
    omega
  have hs : e.syms d.w = bitsToSyms (descEntryKeyBits d.w e ++ descActBits d.w e.act) := by
    simp [DescEntry.syms,descEntryKeyBits,descActBits,List.append_assoc]
  unfold nativeEntryLiteral
  rw [nativeEntrySlot_exact _ _ hi]
  change descBitPlane ((e.syms d.w).flatMap Γw.encode) (2*d.w+16) = _
  rw [hs,← hh,descBitPlane_encode]

theorem nativeEntryKeyOutput_exact (d : TMDesc) (i : Nat) (hi : i < d.entries.length) :
    nativeEntryKey d.w i (encodeDesc d) = descEntryKeyBits d.w d.entries[i] ∧
    nativeEntryOutput d.w i (encodeDesc d) = descActBits d.w d.entries[i].act := by
  have hk : (descEntryKeyBits d.w d.entries[i]).length = d.w+6 := by
    simp [descEntryKeyBits,Nat.length_toBits,Γ.length_encode]
  unfold nativeEntryKey nativeEntryOutput
  rw [nativeEntryLiteral_exact _ _ hi,← hk,List.take_left,List.drop_left]
  exact ⟨rfl,rfl⟩


abbrev nativePresent (u i : Nat) (desc : List Bool) : Prop :=
  nativeEntryStart u i+2*(2*u+16) ≤ desc.length

theorem nativePresent_iff (d : TMDesc) (i : Nat) :
    nativePresent d.w i (encodeDesc d) ↔ i < d.entries.length := by
  have hd : (encodeDesc d).length =
      2*(2*d.w+2+d.entries.length*(2*d.w+17)+1) := by
    unfold encodeDesc TMDesc.syms
    simp only [List.flatMap_append,List.length_append]
    rw [fixedBlocksEncodeLength]
    simp only [fixedEncodeLength,bitsToSyms_length,Nat.length_toBits,List.length_cons,List.length_nil]
    omega
  unfold nativePresent nativeEntryStart
  rw [hd]
  constructor
  · intro hh
    by_contra hn
    have hc := Nat.mul_le_mul_right (2*d.w+17) (by omega : d.entries.length ≤ i)
    omega
  · intro hh
    have hc := Nat.mul_le_mul_right (2*d.w+17) (show i+1 ≤ d.entries.length by omega)
    rw [Nat.add_mul,Nat.one_mul] at hc
    omega

def nativeRuleKey (w u i : Nat) (desc : List Bool) :=
  let raw := nativeEntryKey u i desc
  leftPad w (raw.take u) ++ raw.drop u

theorem nativeRuleKey_mem_FP {W U I : List Bool → Nat} {desc : List Bool → List Bool}
    (hw : UnaryFn W) (hu : UnaryFn U) (hi : UnaryFn I) (hd : desc ∈ FP) :
    (fun z => nativeRuleKey (W z) (U z) (I z) (desc z)) ∈ FP := by
  have hk := nativeEntryKey_mem_FP hu hi hd
  exact Cobham.appendFn_mem_FP (leftPad_mem_FP hw (take_mem_FP hk hu)) (drop_mem_FP hk hu)

theorem nativeRuleKey_exact (d : TMDesc) (i w : Nat) (hi : i < d.entries.length)
    (hwu : d.w≤w) (hwf : d.WF) :
    nativeRuleKey w d.w i (encodeDesc d) =
      Nat.toBits w d.entries[i].q ++ d.entries[i].si.encode ++
        d.entries[i].sw.encode ++ d.entries[i].so.encode := by
  unfold nativeRuleKey
  rw [(nativeEntryKeyOutput_exact _ _ hi).1]
  simp only [descEntryKeyBits,List.append_assoc]
  rw [List.take_left' (Nat.length_toBits _ _),List.drop_left' (Nat.length_toBits _ _)]
  rw [leftPad_toBits _ (by simpa only [Nat.length_toBits] using hwu),
    Nat.fromBits_toBits (hwf.entries_q_lt _ (List.getElem_mem hi))]

private theorem deltaEqWordFP {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred (fun z => a z = b z) := by
  have hlen := FPPred.eq (UnaryFn.length ha) (UnaryFn.length hb)
  have hi := FPPred.getBit (mem_FP_comp pairFst_mem_FP ha) UnaryFn.index
  have hj := FPPred.getBit (mem_FP_comp pairFst_mem_FP hb) UnaryFn.index
  have hbit : FPPred (fun z => (a (pairFst z))[(pairSnd z).length]?.getD false =
      (b (pairFst z))[(pairSnd z).length]?.getD false) := by
    apply ((hi.and hj).or (hi.not.and hj.not)).of_iff
    intro z
    dsimp
    cases (a (pairFst z))[(pairSnd z).length]?.getD false <;>
      cases (b (pairFst z))[(pairSnd z).length]?.getD false <;> decide
  apply (hlen.and (hbit.forall_lt (UnaryFn.length ha))).of_iff
  intro z
  constructor
  · rintro ⟨hLen,h⟩
    apply List.ext_get hLen
    intro i hi hj
    have he := h i hi
    change (a z)[i] = (b z)[i]
    simpa only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using he
  · intro he
    exact ⟨congrArg List.length he, fun i hi => by simp [he]⟩


def nativeScanPacket (w u : Nat) (desc key : List Bool) : List Bool :=
  pair (pair (List.replicate w true) (List.replicate u true)) (pair desc key)

def scanWidth (z : List Bool) := (pairFst (pairFst z)).length
def scanNWidth (z : List Bool) := (pairSnd (pairFst z)).length
def scanDesc (z : List Bool) := pairFst (pairSnd z)
def scanKey (z : List Bool) := pairSnd (pairSnd z)

def nativeRuleProbe (z : List Bool) : List Bool :=
  let p := pairFst z
  let i := (pairSnd z).length
  let u := scanNWidth p
  let desc := scanDesc p
  if nativePresent u i desc ∧ nativeRuleKey (scanWidth p) u i desc=scanKey p then [true] else []

theorem nativeRuleProbe_mem_FP : nativeRuleProbe ∈ FP := by
  have hw0 : UnaryFn scanWidth := UnaryFn.length (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  have hu0 : UnaryFn scanNWidth := UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  have hd0 : scanDesc ∈ FP := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have hk0 : scanKey ∈ FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  let hw := hw0.lift
  let hu := hu0.lift
  let hi := UnaryFn.index
  let hd := mem_FP_comp pairFst_mem_FP hd0
  let hk := mem_FP_comp pairFst_mem_FP hk0
  let two := UnaryFn.const 2
  let a := two.mul hu
  let hst := two.mul ((a.add two).add (hi.mul (a.add (UnaryFn.const 17))))
  let hlen := two.mul (a.add (UnaryFn.const 16))
  have hp := FPPred.le (hst.add hlen) (UnaryFn.length hd)
  have hm := deltaEqWordFP (nativeRuleKey_mem_FP hw hu hi hd) hk
  exact (hp.and hm).ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [])

def nativeScanIndex (w u : Nat) (desc key : List Bool) : Nat :=
  (findFirst nativeRuleProbe
    (pair (List.replicate desc.length true) (nativeScanPacket w u desc key))).length

def nativeScannedRule (w u : Nat) (desc key : List Bool) : List Bool :=
  let i := nativeScanIndex w u desc key
  if i < desc.length then nativeEntryOutput u i desc else []

theorem nativeScannedRule_mem_FP {W U : List Bool → Nat} {desc key : List Bool → List Bool}
    (hw : UnaryFn W) (hu : UnaryFn U) (hd : desc ∈ FP) (hk : key ∈ FP) :
    (fun z => nativeScannedRule (W z) (U z) (desc z) (key z)) ∈ FP := by
  have hp : (fun z => nativeScanPacket (W z) (U z) (desc z) (key z)) ∈ FP :=
    Cobham.pairFn_mem_FP (Cobham.pairFn_mem_FP hw.mem_FP hu.mem_FP) (Cobham.pairFn_mem_FP hd hk)
  have hf := mem_FP_comp (Cobham.pairFn_mem_FP (UnaryFn.length hd).mem_FP hp)
    (findFirst_mem_FP nativeRuleProbe_mem_FP)
  have hi : UnaryFn (fun z => nativeScanIndex (W z) (U z) (desc z) (key z)) := UnaryFn.length hf
  exact (FPPred.lt hi (UnaryFn.length hd)).ite_mem_FP
    (nativeEntryOutput_mem_FP hu hi hd) (constFn_mem_FP [])

def stepDeltaQuery (w k : Nat) (input row : List Bool) : List Bool :=
  slotSlice row (2+w) w ++ stepReadTripleLiteral w k input row

theorem stepDeltaQuery_mem_FP {W K : List Bool → Nat} {input row : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hi : input ∈ FP) (hr : row ∈ FP) :
    (fun z => stepDeltaQuery (W z) (K z) (input z) (row z)) ∈ FP :=
  Cobham.appendFn_mem_FP (slotSlice_mem_FP hr ((UnaryFn.const 2).add hw) hw)
    (stepReadTripleLiteral_mem_FP hw hk hi hr)

theorem initialValueBits_encode (g : Γ) : initialValueBits g = g.encode := by
  cases g <;> rfl

theorem stepDeltaQuery_exact {k w t : Nat} (d : TMDesc) (input row : List Bool)
    (m : Meta d.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hs : decodeTrialBits w (nativeTrialDecodeState d) row = some (.closure t m a v)) :
    stepDeltaQuery w k input row = Nat.toBits w m.state.val ++
      ((Tape.init (input.map Γ.ofBool)).cells m.inputHead).encode ++
      (v (.inr false)).encode ++ (v (.inr true)).encode := by
  have hlen : row.length = trialBitLength k w := by
    by_contra h
    simp [decodeTrialBits,h] at hs
  have hl : (slotSlice row (2+w) w).length = w := by
    simp only [slotSlice,List.length_take,List.length_drop]
    unfold trialBitLength at hlen
    omega
  have hs0 := (closure_decoded_original_fields _ row t m a v hs).2.1
  have hv : readNatField row (2+w) w = m.state.val := by
    unfold nativeTrialDecodeState at hs0
    split at hs0
    · exact congrArg Fin.val ((Option.some.inj hs0))
    · contradiction
  have hse : slotSlice row (2+w) w = Nat.toBits w m.state.val := by
    have h := Nat.toBits_fromBits (slotSlice row (2+w) w)
    rw [hl] at h
    change Nat.toBits w (readNatField row (2+w) w) = _ at h
    rw [hv] at h
    exact h.symm
  rw [stepDeltaQuery,hse,stepReadTripleLiteral_exact _ _ _ _ _ _ hs]
  simp [initialValueBits_encode,List.append_assoc]


private theorem descKey_eq {w : Nat} {q p : Nat}
    (hq : q < 2^w) (hp : p < 2^w) (a b c d e f : Γ) :
    Nat.toBits w q ++ a.encode ++ b.encode ++ c.encode =
      Nat.toBits w p ++ d.encode ++ e.encode ++ f.encode ↔
    q=p ∧ a=d ∧ b=e ∧ c=f := by
  simp only [List.append_assoc]
  constructor
  · intro h
    have hLen := (Nat.length_toBits w q).trans (Nat.length_toBits w p).symm
    obtain ⟨h0,h1⟩ := List.append_inj h hLen
    obtain ⟨h2,h3⟩ := List.append_inj h1 ((Γ.length_encode a).trans (Γ.length_encode d).symm)
    obtain ⟨h4,h5⟩ := List.append_inj h3 ((Γ.length_encode b).trans (Γ.length_encode e).symm)
    have h' := congrArg Nat.fromBits h0
    rw [Nat.fromBits_toBits hq,Nat.fromBits_toBits hp] at h'
    refine ⟨h',?_,?_,?_⟩
    · simpa using congrArg decΓ h2
    · simpa using congrArg decΓ h4
    · simpa using congrArg decΓ h5
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

def canonicalLookupTest (q : Nat) (si sw so : Γ) (e : DescEntry) : Bool :=
  e.q == q && e.si == si && e.sw == sw && e.so == so

private theorem nativeProbe_exact (D : TMDesc) (w q i : Nat) (si sw so : Γ)
    (hwu : D.w≤w) (hq : q < 2^w) (wf : D.WF) :
    let key := Nat.toBits w q ++ si.encode ++ sw.encode ++ so.encode
    let x := nativeScanPacket w D.w (encodeDesc D) key
    (nativeRuleProbe (pair x (List.replicate i true))).length ≠ 0 ↔
      ∃ hi : i < D.entries.length, canonicalLookupTest q si sw so D.entries[i] = true := by
  dsimp only
  unfold nativeRuleProbe
  simp only [nativeScanPacket,scanWidth,scanNWidth,scanDesc,scanKey, pairFst_pair,pairSnd_pair,
    List.length_replicate]
  simp only [nativePresent_iff]
  by_cases hi : i < D.entries.length
  · simp only [hi,true_and,(nativeRuleKey_exact _ _ _ hi hwu wf)]
    have hqi : D.entries[i].q < 2^w :=
      (wf.entries_q_lt _ (List.getElem_mem hi)).trans_le
        (Nat.pow_le_pow_right (by decide) hwu)
    simp only [descKey_eq hqi hq _ _ _ _ _ _]
    simp [canonicalLookupTest,Bool.and_eq_true, and_assoc]
  · simp [hi]

private theorem absent_scan_length {E : List Bool → List Bool} {x : List Bool} {n : ℕ}
    (h : ∀ i < n, (E (pair x (List.replicate i true))).length = 0) :
    (findFirst E (pair (List.replicate n true) x)).length = n := by
  classical
  rw [length_findFirst]
  have hr (j : Nat) (hj : j ∈ Finset.range n) :
      (∑ k ∈ Finset.range (j+1), (E (pair x (List.replicate k true))).length) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hj hi
    exact h i (by omega)
  calc
    _ = ∑ _ ∈ Finset.range n, (1:Nat) := Finset.sum_congr rfl (fun j hj => by rw [hr j hj,ite_eq_left rfl])
    _ = n := by simp

/-- The byte producer honors the native first-match rule, not just some
matching rule. Empty output is the genuine miss marker. -/
theorem nativeScannedRule_exact (D : TMDesc) (w q : Nat) (si sw so : Γ)
    (hwu : D.w≤w) (hq : q < 2^w) (wf : D.WF) :
    nativeScannedRule w D.w (encodeDesc D)
      (Nat.toBits w q ++ si.encode ++ sw.encode ++ so.encode) =
    match D.entries.find? (canonicalLookupTest q si sw so) with
    | some e => descActBits D.w e.act
    | none => [] := by
  let d := encodeDesc D
  let key := Nat.toBits w q ++ si.encode ++ sw.encode ++ so.encode
  let x := nativeScanPacket w D.w d key
  let P := canonicalLookupTest q si sw so
  have hb (i : Nat) :
      (nativeRuleProbe (pair x (List.replicate i true))).length ≠ 0 ↔
        ∃ hi : i < D.entries.length, P D.entries[i] = true :=
    nativeProbe_exact D w q i si sw so hwu hq wf
  change nativeScannedRule w D.w d key = match D.entries.find? P with
    | some e => descActBits D.w e.act
    | none => []
  cases hs : D.entries.find? P with
  | none =>
    have h := List.find?_eq_none.mp hs
    have hz (i : Nat) (_ : i < d.length) :
        (nativeRuleProbe (pair x (List.replicate i true))).length = 0 := by
      by_contra hn
      obtain ⟨hi,hj⟩ := (hb i).mp hn
      exact h _ (List.getElem_mem hi) hj
    have he : nativeScanIndex w D.w d key = d.length := absent_scan_length hz
    simp [nativeScannedRule,he]
  | some e =>
    obtain ⟨he, i,hi,hei,hmin⟩ := List.find?_eq_some_iff_getElem.mp hs
    have hz (j : Nat) (hj : j < i) :
        (nativeRuleProbe (pair x (List.replicate j true))).length = 0 := by
      by_contra hn
      obtain ⟨_,he⟩ := (hb j).mp hn
      have hm := hmin j hj
      simp [he] at hm
    have hp : nativePresent D.w i d := (nativePresent_iff D i).mpr hi
    have hic : i < d.length := by
      unfold nativePresent nativeEntryStart at hp
      have hm : i ≤ i*(2*D.w+17) := by
        simpa using Nat.mul_le_mul_left i (by omega : 1 ≤ 2*D.w+17)
      omega
    have hbit : (nativeRuleProbe (pair x (List.replicate i true))).length ≠ 0 :=
      (hb i).mpr ⟨hi,by simpa only [hei] using he⟩
    have hiScan : nativeScanIndex w D.w d key = i := length_findFirst_eq hic hbit hz
    unfold nativeScannedRule
    rw [hiScan,ite_eq_left hic,(nativeEntryKeyOutput_exact _ _ hi).2,hei]

def stepScannedRule (w k u : Nat) (desc input row : List Bool) : List Bool :=
  nativeScannedRule w u desc (stepDeltaQuery w k input row)

theorem stepScannedRule_mem_FP {W K U : List Bool → Nat} {desc input row : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hu : UnaryFn U)
    (hd : desc ∈ FP) (hi : input ∈ FP) (hr : row ∈ FP) :
    (fun z => stepScannedRule (W z) (K z) (U z) (desc z) (input z) (row z)) ∈ FP :=
  nativeScannedRule_mem_FP hw hu hd (stepDeltaQuery_mem_FP hw hk hi hr)

theorem stepScannedRule_exact {k w t : Nat} (D : TMDesc) (input row : List Bool)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hwu : D.w≤w) (wf : D.WF)
    (hs : decodeTrialBits w (nativeTrialDecodeState D) row = some (.closure t m a v)) :
    let si := (Tape.init (input.map Γ.ofBool)).cells m.inputHead
    let sw := v (.inr false)
    let so := v (.inr true)
    stepScannedRule w k D.w (encodeDesc D) input row =
    match D.entries.find? (canonicalLookupTest m.state.val si sw so) with
    | some e => descActBits D.w e.act
    | none => [] := by
  dsimp only
  unfold stepScannedRule
  rw [stepDeltaQuery_exact _ _ _ _ _ _ hs]
  have hs0 := (closure_decoded_original_fields _ row t m a v hs).2.1
  have h : m.state.val = readNatField row (2+w) w := by
    unfold nativeTrialDecodeState at hs0
    split at hs0
    · exact (congrArg Fin.val (Option.some.inj hs0)).symm
    · contradiction
  have hq : m.state.val<2^w := by
    rw [h]
    unfold readNatField
    exact (Nat.fromBits_lt_pow_length _).trans_le
      (Nat.pow_le_pow_right (by decide) (by simp [List.length_take]))
  exact nativeScannedRule_exact _ _ _ _ _ _ hwu hq wf

#print axioms nativeEntrySlot_exact
#print axioms nativeEntryKey_mem_FP
#print axioms nativeEntryOutput_mem_FP
#print axioms nativeEntryKeyOutput_exact
#print axioms nativePresent_iff
#print axioms nativeRuleKey_exact
#print axioms nativeScannedRule_mem_FP
#print axioms stepDeltaQuery_exact
#print axioms nativeScannedRule_exact
#print axioms stepScannedRule_mem_FP
#print axioms stepScannedRule_exact
end PNPBlueprint.FixedAlternation.NativeSafety
