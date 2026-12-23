import PNPBlueprint.SingleClockFixedNativeAlternationFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

/-- Unsigned comparison for two arbitrary widths; only bit lengths are
converted to unary, not the encoded addresses. -/
def binaryWordLE (a b : List Bool) : Prop :=
  let w := max a.length b.length
  ¬ nativeBinaryLess (leftPad w b) (leftPad w a)

theorem binaryWordLE_FP {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred (fun z => binaryWordLE (a z) (b z)) := by
  have hw := (UnaryFn.length ha).max (UnaryFn.length hb)
  exact (nativeBinaryLess_FP (leftPad_mem_FP hw hb) (leftPad_mem_FP hw ha)).not

theorem binaryWordLE_exact (a b : List Bool) :
    binaryWordLE a b ↔ Nat.fromBits a ≤ Nat.fromBits b := by
  let w := max a.length b.length
  have ha := le_max_left a.length b.length
  have hb := le_max_right a.length b.length
  have haf : Nat.fromBits a < 2^w :=
    (Nat.fromBits_lt_pow_length a).trans_le (Nat.pow_le_pow_right (by decide) ha)
  have hbf : Nat.fromBits b < 2^w :=
    (Nat.fromBits_lt_pow_length b).trans_le (Nat.pow_le_pow_right (by decide) hb)
  unfold binaryWordLE
  dsimp only
  rw [nativeBinaryLess_exact,leftPad_toBits _ hb,leftPad_toBits _ ha,
    Nat.length_toBits,Nat.length_toBits,Nat.fromBits_toBits haf,Nat.fromBits_toBits hbf]
  simp

/-- N is supplied in the actual packet convention Nat.bits (little endian).
Read only the finite descriptor; a zero pad and the blank tail are distinct
without ever writing the long zero list. The leading marker is unchanged. -/
noncomputable def virtualOwnRead (desc totalLE addr : List Bool) : List Bool :=
  let prefixRead := initWordBits desc (Nat.fromBits addr)
  if prefixRead = [true,false] then
    @ite _ (binaryWordLE addr totalLE.reverse) (Classical.propDecidable _)
      [false,false] [true,false]
  else prefixRead

theorem virtualOwnRead_mem_FP {desc totalLE addr : List Bool → List Bool}
    (hd : desc ∈ FP) (hn : totalLE ∈ FP) (ha : addr ∈ FP) :
    (fun z => virtualOwnRead (desc z) (totalLE z) (addr z)) ∈ FP := by
  classical
  have hr := initWordBits_binary_mem_FP hd ha
  have hc := binaryWordLE_FP ha (mem_FP_comp hn reverse_mem_FP)
  have h := (nativeStepWordEq_FP hr (constFn_mem_FP [true,false])).ite_mem_FP
    (hc.ite_mem_FP (constFn_mem_FP [false,false]) (constFn_mem_FP [true,false])) hr
  apply mem_FP_of_eq h
  intro z
  unfold virtualOwnRead
  rfl

theorem virtualOwnRead_exact (desc : List Bool) (pad : Nat) (addr : List Bool) :
    let original := desc ++ List.replicate pad false
    virtualOwnRead desc original.length.bits addr = initWordBits original (Nat.fromBits addr) := by
  dsimp only
  let N := (desc ++ List.replicate pad false).length
  let p := Nat.fromBits addr
  change virtualOwnRead desc N.bits addr = _
  have he : Nat.fromBits N.bits.reverse = N := by
    change Nat.fromBitsLE N.bits = N
    exact Nat.fromBitsLE_bits _
  have hlen : N = desc.length + pad := by simp [N]
  unfold virtualOwnRead
  dsimp only
  have hc : binaryWordLE addr N.bits.reverse ↔ p ≤ N := by rw [binaryWordLE_exact,he]
  change (if initWordBits desc p = [true,false] then _ else initWordBits desc p) = initWordBits _ p
  by_cases h0 : p = 0
  · simp [initWordBits,h0]
  · by_cases hp : p ≤ desc.length
    · have hi : p-1 < desc.length := by omega
      have ht : p ≤ N := hp.trans (by omega)
      have hr : initWordBits desc p = [false,desc[p-1]?.getD false] := by
        unfold initWordBits
        rw [if_neg h0,if_pos hp]
      have hx : initWordBits (desc ++ List.replicate pad false) p =
          [false,desc[p-1]?.getD false] := by
        unfold initWordBits
        rw [if_neg h0,if_pos ht,List.getElem?_append_left hi]
      rw [hr,hx]
      rfl
    · have hpre : initWordBits desc p = [true,false] := by
        unfold initWordBits; rw [if_neg h0,if_neg hp]
      rw [hpre,if_pos rfl,propext hc]
      by_cases hn : p ≤ N
      · have hq : desc.length ≤ p-1 := by omega
        have ht : p-1-desc.length < pad := by omega
        unfold initWordBits
        rw [if_pos hn,if_neg h0,if_pos hn,List.getElem?_append_right hq]
        simp [List.getElem?_replicate,ht]
      · unfold initWordBits
        rw [if_neg hn,if_neg h0,if_neg hn]

noncomputable def virtualStepReadTriple (w k : Nat) (desc total row : List Bool) : List Bool :=
  virtualOwnRead desc total (slotSlice row (2+2*w) w) ++
    physicalKeepValueBits w k row k ++ physicalKeepValueBits w k row (k+1)

theorem virtualStepReadTriple_mem_FP {W K : List Bool → Nat} {d n r : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hd : d ∈ FP) (hn : n ∈ FP) (hr : r ∈ FP) :
    (fun z => virtualStepReadTriple (W z) (K z) (d z) (n z) (r z)) ∈ FP :=
  Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (virtualOwnRead_mem_FP hd hn
      (slotSlice_mem_FP hr ((UnaryFn.const 2).add ((UnaryFn.const 2).mul hw)) hw))
      (physicalKeepValueBits_mem_FP hw hk hk hr))
    (physicalKeepValueBits_mem_FP hw hk (hk.add (UnaryFn.const 1)) hr)

theorem virtualStepReadTriple_exact (w k : Nat) (desc row : List Bool) (pad : Nat) :
    let x := desc ++ List.replicate pad false
    virtualStepReadTriple w k desc x.length.bits row = stepReadTripleLiteral w k x row := by
  dsimp only
  unfold virtualStepReadTriple stepReadTripleLiteral
  rw [virtualOwnRead_exact] <;> rfl

end PNPBlueprint.FixedAlternation.NativeSafety


namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

def virtualInitSlot (w : Nat) (desc total row : List Bool) (i : Nat) : List Bool :=
  let pos := 2+5*w+i*(w+1)
  let word := if row[pos]?.getD false then pair desc total else total
  initWordBits word (readNatField row (pos+1) w)

theorem virtualInitSlot_mem_FP {W I : List Bool → Nat} {d n r : List Bool → List Bool}
    (hw : UnaryFn W) (hi : UnaryFn I) (hd : d ∈ FP) (hn : n ∈ FP) (hr : r ∈ FP) :
    (fun z => virtualInitSlot (W z) (d z) (n z) (r z) (I z)) ∈ FP := by
  let hpos := ((UnaryFn.const 2).add ((UnaryFn.const 5).mul hw)).add (hi.mul (hw.add (UnaryFn.const 1)))
  have hword := (FPPred.getBit hr hpos).ite_mem_FP (Cobham.pairFn_mem_FP hd hn) hn
  exact initWordBits_binary_mem_FP hword (slotSlice_mem_FP hr (hpos.add (UnaryFn.const 1)) hw)

def virtualInitPayload (w k : Nat) (phase desc total row : List Bool) : List Bool :=
  Nat.toBits w 0 ++ leftPad w phase ++ Nat.toBits w (desc.length+1) ++
    Nat.toBits w (total.length+1) ++ Nat.toBits w ((pair desc total).length+1) ++
    ((row.drop (2+5*w)).take (k*(w+1))) ++ (List.range k).flatMap (virtualInitSlot w desc total row)

theorem virtualInitPayload_mem_FP {W K : List Bool → Nat} {p d n r : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hp : p ∈ FP) (hd : d ∈ FP) (hn : n ∈ FP) (hr : r ∈ FP) :
    (fun z => virtualInitPayload (W z) (K z) (p z) (d z) (n z) (r z)) ∈ FP := by
  have hslot := virtualInitSlot_mem_FP hw.lift UnaryFn.index
    (mem_FP_comp pairFst_mem_FP hd) (mem_FP_comp pairFst_mem_FP hn) (mem_FP_comp pairFst_mem_FP hr)
  have hv := flatMap_range_mem_FP hslot hk.mem_FP
  simp only [List.length_replicate,Function.comp_apply,pairFst_pair,pairSnd_pair] at hv
  let plus1 := fun {f : List Bool → List Bool} (h : f ∈ FP) => (UnaryFn.length h).add (UnaryFn.const 1)
  have ha := slotSlice_mem_FP hr ((UnaryFn.const 2).add ((UnaryFn.const 5).mul hw))
    (hk.mul (hw.add (UnaryFn.const 1)))
  simp only [virtualInitPayload,List.append_assoc]
  exact Cobham.appendFn_mem_FP (fixedNatBits_mem_FP hw (UnaryFn.const 0))
    (Cobham.appendFn_mem_FP (leftPad_mem_FP hw hp)
    (Cobham.appendFn_mem_FP (fixedNatBits_mem_FP hw (plus1 hd))
    (Cobham.appendFn_mem_FP (fixedNatBits_mem_FP hw (plus1 hn))
    (Cobham.appendFn_mem_FP (fixedNatBits_mem_FP hw (plus1 (Cobham.pairFn_mem_FP hd hn)))
    (Cobham.appendFn_mem_FP ha hv)))))

noncomputable def virtualInitArm (w k : Nat) (code phase desc total row : List Bool) : List Bool :=
  @ite _ (rawForbidDistinct (initGuardPacket w k code row))
    (Classical.propDecidable _)
    [(strictCircuitResult (pair code (virtualInitPayload w k phase desc total row))).head?.getD false]
    [true]

theorem virtualInitArm_mem_FP {W K : List Bool → Nat} {c p d n r : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hc : c ∈ FP) (hp : p ∈ FP) (hd : d ∈ FP)
    (hn : n ∈ FP) (hr : r ∈ FP) :
    (fun z => virtualInitArm (W z) (K z) (c z) (p z) (d z) (n z) (r z)) ∈ FP := by
  classical
  have hpack : (fun z => initGuardPacket (W z) (K z) (c z) (r z)) ∈ FP :=
    Cobham.pairFn_mem_FP (Cobham.pairFn_mem_FP hw.mem_FP hk.mem_FP) (Cobham.pairFn_mem_FP hc hr)
  have he := mem_FP_comp
    (Cobham.pairFn_mem_FP hc (virtualInitPayload_mem_FP hw hk hp hd hn hr))
    strictCircuitResult_mem_FP
  exact (rawForbidDistinct_FP.comp hpack).ite_mem_FP
    (mem_FP_of_eq (getBit_mem_FP he (UnaryFn.const 0)) (fun z => by
      dsimp only [Function.comp_apply]
      cases strictCircuitResult (pair (c z) (virtualInitPayload (W z) (K z) (p z) (d z) (n z) (r z))) <;> rfl))
    (constFn_mem_FP [true])

theorem virtualInitArm_exact (w k : Nat) (code phase desc junk row : List Bool) :
    virtualInitArm w k code phase desc (desc++junk).length.bits row =
      initGuardedFieldsCall w k code phase desc junk row := rfl

noncomputable def virtualStepKey (w k : Nat) (desc total row : List Bool) :=
  slotSlice row (2+w) w ++ virtualStepReadTriple w k desc total row

theorem virtualStepKey_mem_FP {W K : List Bool → Nat} {d n r : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hd : d ∈ FP) (hn : n ∈ FP) (hr : r ∈ FP) :
    (fun z => virtualStepKey (W z) (K z) (d z) (n z) (r z)) ∈ FP :=
  Cobham.appendFn_mem_FP (slotSlice_mem_FP hr ((UnaryFn.const 2).add hw) hw)
    (virtualStepReadTriple_mem_FP hw hk hd hn hr)

noncomputable def virtualStepAction (w k u : Nat) (desc total row : List Bool) : List Bool :=
  let triple := virtualStepReadTriple w k desc total row
  let scan := nativeScannedRule w u desc (virtualStepKey w k desc total row)
  nativeInterpretedAct w u (if scan.length=0 then nativeDefaultLiteral u desc triple else scan) triple

theorem virtualStepAction_mem_FP {W K U : List Bool → Nat} {d n r : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hu : UnaryFn U) (hd : d ∈ FP) (hn : n ∈ FP) (hr : r ∈ FP) :
    (fun z => virtualStepAction (W z) (K z) (U z) (d z) (n z) (r z)) ∈ FP := by
  have ht := virtualStepReadTriple_mem_FP hw hk hd hn hr
  have hscan := nativeScannedRule_mem_FP hw hu hd (virtualStepKey_mem_FP hw hk hd hn hr)
  exact nativeInterpretedAct_mem_FP hw hu
    ((FPPred.eq (UnaryFn.length hscan) (UnaryFn.const 0)).ite_mem_FP
      (nativeDefaultLiteral_mem_FP hu hd ht) hscan) ht

theorem virtualStepAction_exact (w k u : Nat) (desc row : List Bool) (pad : Nat) :
    let input := desc ++ List.replicate pad false
    virtualStepAction w k u desc input.length.bits row =
      stepInterpretedActLiteral w k u desc input row := by
  dsimp only
  unfold virtualStepAction virtualStepKey stepInterpretedActLiteral stepTransitionActLiteral stepScannedRule stepDeltaQuery
  rw [virtualStepReadTriple_exact]

noncomputable def virtualStepArm (w k u : Nat) (code desc total deadline row : List Bool) : List Bool :=
  @ite _ (stepActiveLiteral w k u desc deadline row ∧ allGuardedKeepPass w k code row)
    (Classical.propDecidable _)
    [(strictCircuitResult (pair code
       (stepSuccessorPieces w k row (virtualStepAction w k u desc total row)))).head?.getD false]
    [true]

theorem virtualStepArm_mem_FP {W K U : List Bool → Nat} {c desc n d r : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hu : UnaryFn U) (hc : c ∈ FP) (hx : desc ∈ FP)
    (hn : n ∈ FP) (hd : d ∈ FP) (hr : r ∈ FP) :
    (fun z => virtualStepArm (W z) (K z) (U z) (c z) (desc z) (n z) (d z) (r z)) ∈ FP := by
  classical
  have hp := stepSuccessorPieces_mem_FP hw hk hr (virtualStepAction_mem_FP hw hk hu hx hn hr)
  have he := mem_FP_comp (Cobham.pairFn_mem_FP hc hp) strictCircuitResult_mem_FP
  refine mem_FP_of_eq
    (((stepActiveLiteral_FP hw hk hu hx hd hr).and (allGuardedKeepPass_FP hw hk hc hr)).ite_mem_FP
      (getBit_mem_FP he (UnaryFn.const 0)) (constFn_mem_FP [true])) ?_
  intro z
  unfold virtualStepArm
  dsimp only [Function.comp_apply]
  by_cases hg : stepActiveLiteral (W z) (K z) (U z) (desc z) (d z) (r z) ∧
      allGuardedKeepPass (W z) (K z) (c z) (r z)
  · rw [if_pos hg,if_pos hg]
    have eq (v : List Bool) : [v[0]?.getD false] = [v.head?.getD false] := by
      cases v <;> rfl
    exact eq _
  · rw [if_neg hg,if_neg hg]

theorem virtualStepArm_exact (w k u : Nat) (code desc deadline row : List Bool) (pad : Nat) :
    let x := desc ++ List.replicate pad false
    virtualStepArm w k u code desc x.length.bits deadline row =
      stepOriginalFieldsCall w k u code desc deadline x row := by
  dsimp only
  unfold virtualStepArm stepOriginalFieldsCall stepSuccessorLiteral
  rw [virtualStepAction_exact]

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.virtualOwnRead_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.virtualOwnRead_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.virtualStepReadTriple_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.virtualStepReadTriple_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.virtualInitArm_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.virtualInitArm_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.virtualStepArm_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.virtualStepArm_mem_FP
