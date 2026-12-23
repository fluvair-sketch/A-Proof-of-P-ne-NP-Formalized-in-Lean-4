import PNPBlueprint.SingleClockActualCheckpointInit
import PNPBlueprint.SingleClockActualReferenceFields
import Complexitylib.Classes.P.NatCodes
import Complexitylib.Classes.P.StringAccess
import Complexitylib.Classes.P.Range
import Complexitylib.Classes.P.Cobham.Internal.Reverse

/-! FP INIT query builder on genuine available outer fields. Original
writable words are computed from description+junk, bounded bit
reads never unary-expand a huge address, and all k slots are gathered
in their original order. Not yet the whole raw dispatcher in FP. -/
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

def initWordBits (word : List Bool) (p : Nat) : List Bool :=
  if p=0 then [true,true]
  else if p≤word.length then [false,word[p-1]?.getD false]
  else [true,false]

theorem initWordBits_exact (word : List Bool) (p : Nat) :
    initWordBits word p = initialValueBits ((Tape.init (word.map Γ.ofBool)).cells p) := by
  cases p with
  | zero => simp [initWordBits,initialValueBits]
  | succ j =>
    rw [Tape.init_cells_succ]
    by_cases h : j+1≤word.length
    · have hj : j<word.length := by omega
      simp only [initWordBits,Nat.succ_ne_zero,if_false,if_pos h,Nat.add_sub_cancel,
        List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]
      cases word[j] <;> rfl
    · have hj : word.length ≤ j := by omega
      simp [initWordBits,h,List.getElem?_map,List.getElem?_eq_none hj,initialValueBits]

theorem initWordBits_cap (word : List Bool) (p : Nat) :
    initWordBits word (min p (word.length+1)) = initWordBits word p := by
  by_cases h : p≤word.length+1
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega)]
    have neg : ¬ p≤word.length := by omega
    have ne : p≠0 := by omega
    simp [initWordBits,neg,ne]

theorem initWordBits_mem_FP {f : List Bool → List Bool} {P : List Bool → Nat}
    (hf : f ∈ FP) (hP : UnaryFn P) :
    (fun z => initWordBits (f z) (P z)) ∈ FP := by
  unfold initWordBits
  exact (FPPred.eq hP (UnaryFn.const 0)).ite_mem_FP
    (constFn_mem_FP [true,true])
    ((FPPred.le hP (UnaryFn.length hf)).ite_mem_FP
      (mem_FP_comp (getBit_mem_FP hf (hP.sub (UnaryFn.const 1))) (Cobham.cons_mem_FP false))
      (constFn_mem_FP [true,false]))

theorem initWordBits_binary_mem_FP {f rawBits : List Bool → List Bool}
    (hf : f ∈ FP) (hr : rawBits ∈ FP) :
    (fun z => initWordBits (f z) (Nat.fromBits (rawBits z))) ∈ FP := by
  have hc : UnaryFn fun z => min (Nat.fromBits (rawBits z)) ((f z).length+1) := by
    have h := UnaryFn.fromBitsLE_min (mem_FP_comp hr reverse_mem_FP)
      ((UnaryFn.length hf).add (UnaryFn.const 1))
    simpa only [Function.comp_apply,Nat.fromBitsLE,List.reverse_reverse] using h
  exact mem_FP_of_eq (initWordBits_mem_FP hf hc) fun z => initWordBits_cap _ _

def initSlotBits (w : Nat) (desc junk row : List Bool) (i : Nat) : List Bool :=
  let l := (desc++junk).length.bits
  let pos := 2+5*w+i*(w+1)
  let word := if row[pos]?.getD false then pair desc l else l
  initWordBits word (readNatField row (pos+1) w)

theorem initSlotBits_exact {k : Nat} (w : Nat) (desc junk row : List Bool) (i : Fin k) :
    initSlotBits w desc junk row i.val =
      initialValueBits (checkpointWritable desc junk (initialAddr (k:=k) w row) i) := by
  unfold initSlotBits initialAddr
  dsimp only
  split <;> rename_i h <;> simp [checkpointWritable,initWordBits_exact,h]

theorem initSlotBits_mem_FP
    {W I : List Bool → Nat} {desc junk row : List Bool → List Bool}
    (hW : UnaryFn W) (hI : UnaryFn I) (hd : desc ∈ FP) (hj : junk ∈ FP) (hr : row ∈ FP) :
    (fun z => initSlotBits (W z) (desc z) (junk z) (row z) (I z)) ∈ FP := by
  have hp : UnaryFn (fun z => 2+5*W z+I z*(W z+1)) :=
    ((UnaryFn.const 2).add ((UnaryFn.const 5).mul hW)).add (hI.mul (hW.add (UnaryFn.const 1)))
  have hl := bits_mem_FP (UnaryFn.length (Cobham.appendFn_mem_FP hd hj))
  have hword := (FPPred.getBit hr hp).ite_mem_FP (Cobham.pairFn_mem_FP hd hl) hl
  have hb := take_mem_FP (drop_mem_FP hr (hp.add (UnaryFn.const 1))) hW
  exact initWordBits_binary_mem_FP hword hb

theorem fixedNatBits_mem_FP {W N : List Bool → Nat} (hW : UnaryFn W) (hN : UnaryFn N) :
    (fun z => Nat.toBits (W z) (N z)) ∈ FP := by
  exact mem_FP_of_eq (mem_FP_comp (toBitsLE_mem_FP hW hN) reverse_mem_FP)
    (fun z => by simp [Nat.toBitsLE])

def initFPLiteral (w k : Nat) (stateBits desc junk row : List Bool) : List Bool :=
  let l := (desc++junk).length.bits
  Nat.toBits w 0 ++ leftPad w stateBits ++ Nat.toBits w (desc.length+1) ++
    Nat.toBits w (l.length+1) ++ Nat.toBits w ((pair desc l).length+1) ++
    ((row.drop (2+5*w)).take (k*(w+1))) ++
    (List.range k).flatMap (initSlotBits w desc junk row)

private theorem flatMap_eq_flatten {A : Type} (k : Nat) (F : Nat → List A) :
    (List.range k).flatMap F = (List.ofFn fun i : Fin k => F i.val).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.ofFn_succ',List.concat_eq_append,List.flatten_append,ih]
    simp

theorem initFPLiteral_exact (w k : Nat) (stateBits desc junk row : List Bool)
    (stateFit : stateBits.length ≤ w) :
    initFPLiteral w k stateBits desc junk row =
      checkpointInitialPayload w k (Nat.fromBits stateBits) desc junk row := by
  unfold initFPLiteral checkpointInitialPayload
  rw [leftPad_toBits stateBits stateFit,flatMap_eq_flatten]
  simp only [initSlotBits_exact]

theorem initFPLiteral_mem_FP
    {W K : List Bool → Nat} {st desc junk row : List Bool → List Bool}
    (hW : UnaryFn W) (hK : UnaryFn K) (hs : st ∈ FP) (hd : desc ∈ FP) (hj : junk ∈ FP) (hr : row ∈ FP) :
    (fun z => initFPLiteral (W z) (K z) (st z) (desc z) (junk z) (row z)) ∈ FP := by
  have hl := bits_mem_FP (UnaryFn.length (Cobham.appendFn_mem_FP hd hj))
  have hi := fixedNatBits_mem_FP hW ((UnaryFn.length hd).add (UnaryFn.const 1))
  have hw := fixedNatBits_mem_FP hW ((UnaryFn.length hl).add (UnaryFn.const 1))
  have ho := fixedNatBits_mem_FP hW ((UnaryFn.length (Cobham.pairFn_mem_FP hd hl)).add (UnaryFn.const 1))
  have ha := take_mem_FP (drop_mem_FP hr ((UnaryFn.const 2).add ((UnaryFn.const 5).mul hW)))
    (hK.mul (hW.add (UnaryFn.const 1)))
  have hslot := initSlotBits_mem_FP (hW.lift) UnaryFn.index
    (mem_FP_comp pairFst_mem_FP hd) (mem_FP_comp pairFst_mem_FP hj) (mem_FP_comp pairFst_mem_FP hr)
  have hv : (fun z => (List.range (K z)).flatMap (initSlotBits (W z) (desc z) (junk z) (row z))) ∈ FP := by
    simpa only [List.length_replicate,Function.comp_apply,pairFst_pair,pairSnd_pair] using
      (flatMap_range_mem_FP hslot hK.mem_FP)
  simp only [initFPLiteral,List.append_assoc]
  exact Cobham.appendFn_mem_FP (fixedNatBits_mem_FP hW (UnaryFn.const 0))
    (Cobham.appendFn_mem_FP (leftPad_mem_FP hW hs)
      (Cobham.appendFn_mem_FP hi (Cobham.appendFn_mem_FP hw (Cobham.appendFn_mem_FP ho
        (Cobham.appendFn_mem_FP ha hv)))))

#print axioms initSlotBits_exact
#print axioms initSlotBits_mem_FP
#print axioms initFPLiteral_exact
#print axioms initFPLiteral_mem_FP
end PNPBlueprint.FixedAlternation.NativeSafety