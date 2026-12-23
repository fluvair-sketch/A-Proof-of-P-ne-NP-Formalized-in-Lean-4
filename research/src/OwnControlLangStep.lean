import OwnControlLangRows

/-! Decoding a single variable-arity row recovers the physical
addresses, all writable symbols and the two original head reads. -/
namespace CoastlineQ.Own.ControlLang
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section

variable {D : TMDesc} {w t i : ℕ}

def addr (w : ℕ) (i : Fin (slots w)) := address w i.val
def old (D : TMDesc) (w : ℕ) (c : Cfg 1 D.toTM.Q) (i : Fin (slots w) ⊕ Bool) :=
  viewCell c (extendAddr (viewMeta c) (addr w) i)

private theorem decodeBlock {r tail : Bits} {p w n : ℕ} {tag : Bool}
    (drop : r.drop p = (tag :: Nat.toBits w n) ++ tail) (small : n<2^w) :
    r[p]?.getD false=tag ∧ readNatField r (p+1) w=n := by
  have letter : r[p]? = some tag := calc
    r[p]? = (r.drop p)[0]? := (List.getElem?_drop (xs:=r) (i:=p) (j:=0)).symm
    _ = ((tag :: Nat.toBits w n) ++ tail)[0]? := congrArg (fun b : Bits => b[0]?) drop
    _ = some tag := rfl
  refine ⟨by rw [letter];rfl,?_⟩
  rw [readNatField,←List.drop_drop,drop]
  change Nat.fromBits ((Nat.toBits w n ++ tail).take w) = n
  rw [List.take_left' (Nat.length_toBits _ _),Nat.fromBits_toBits small]

theorem layout_at (pre tail : Bits) (sz : pre.length=2+5*w) :
    initialAddr (k:=slots w) w (pre ++ layout w ++ tail) = addr w := by
  funext i
  obtain ⟨last,drop⟩ := blockAt _ (w+1) (address_len w) i.isLt
  have off : (pre ++ layout w ++ tail).drop (2+5*w+i.val*(w+1)) =
      keepAddressBits w (address w i.val) ++ (last ++ tail) := by
    rw [List.append_assoc,←List.drop_drop,List.drop_left' sz,
      List.drop_append_of_le_length
        ((Nat.mul_le_mul_right (w+1) i.isLt.le).trans_eq (layout_len w).symm),
      layout,drop,List.append_assoc]
  unfold initialAddr addr
  dsimp only
  unfold address at off ⊢
  by_cases small : i.val < w
  · rw [ite_eq_left small,keepAddressBits] at off
    obtain ⟨tag,num⟩ := decodeBlock off (fitsBinary small)
    rw [tag,num,ite_eq_left small];rfl
  have bound : i.val-w<w := by have a := i.isLt;unfold slots at a;omega
  rw [ite_eq_right small,keepAddressBits] at off
  obtain ⟨tag,num⟩ := decodeBlock off (fitsBinary bound)
  rw [tag,num,ite_eq_right small];rfl

theorem raw_addresses (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) :
    initialAddr (k:=slots w) w (raw D w t c) = addr w := by
  let pre := [false,true] ++ typedInvHeader D w t (viewMeta c)
  have sz : pre.length=2+5*w := by
    unfold pre
    rw [List.length_append,header_len]
    rfl
  have h := layout_at pre (values w (viewCell c) ++ initialValueBits (c.work 0).read ++
    initialValueBits c.output.read) sz
  simpa only [raw,pre,List.append_assoc] using h

theorem raw_symbol (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q)
    (j : Fin (slots w) ⊕ Bool) :
    slotSlice (raw D w t c) (2+5*w+slots w*(w+1)+2*rowIndex j) 2 =
      initialValueBits (old D w c j) := by
  let head := [false,true] ++ typedInvHeader D w t (viewMeta c) ++ layout w
  let extra := initialValueBits (c.work 0).read ++ initialValueBits c.output.read
  have sz : head.length=2+5*w+slots w*(w+1) := by
    simp only [head,List.length_append,List.length_cons,List.length_nil,header_len,layout_len]
  have spell : raw D w t c = head ++ (values w (viewCell c) ++ extra) := by
    simp only [raw,head,extra,List.append_assoc]
  rw [slotSlice,spell,←List.drop_drop,List.drop_left' sz]
  cases j with
  | inl j =>
    obtain ⟨tail,drop⟩ := blockAt (fun i => initialValueBits (viewCell c (address w i))) 2
      (fun _ => symbol_len _) j.isLt
    rw [rowIndex,Nat.mul_comm 2 j.val,List.drop_append_of_le_length
      ((Nat.mul_le_mul_right 2 j.isLt.le).trans_eq (values_len w (viewCell c)).symm),
      values,drop,List.append_assoc]
    exact List.take_left' (symbol_len _)
  | inr flag =>
    cases flag
    · rw [rowIndex,Nat.mul_comm 2 (slots w),List.drop_left' (values_len _ _)]
      exact List.take_left' (symbol_len _)
    · rw [rowIndex,Nat.mul_comm 2 (slots w+1),Nat.succ_mul,←List.drop_drop,
        List.drop_left' (values_len _ _)]
      unfold extra
      rw [List.drop_left' (symbol_len _),List.take_of_length_le (symbol_len _).le]
      rfl

theorem raw_values (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) :
    closureOldAddressed (k:=slots w) w (raw D w t c) = old D w c := by
  funext j
  have field := raw_symbol D w t c j
  unfold slotSlice at field
  unfold closureOldAddressed closureOldSymbol readNatField
  rw [field]
  cases old D w c j <;> rfl

variable {c u : Cfg 1 D.toTM.Q}

theorem decode (h : Fits D w t c) :
    decodeTrialBits (k:=slots w) w (nativeTrialDecodeState D) (raw D w t c) =
      some (.closure t (viewMeta c) (addr w) (old D w c)) := by
  have fields := readHeader [false,true] (layout w ++ values w (viewCell c) ++
    initialValueBits (c.work 0).read ++ initialValueBits c.output.read) D w t c
  have z : [false,true] ++ typedInvHeader D w t (viewMeta c) ++
      (layout w ++ values w (viewCell c) ++ initialValueBits (c.work 0).read ++
      initialValueBits c.output.read) = raw D w t c := by simp only [raw,List.append_assoc]
  dsimp only at fields
  rw [z,show [false,true].length=2 by rfl] at fields
  obtain ⟨ht,hq,hi,hw,ho⟩ := fields
  have take {p n : ℕ} (e : slotSlice (raw D w t c) p w = Nat.toBits w n) (l : n<2^w) :
      readNatField (raw D w t c) p w=n := (congrArg Nat.fromBits e).trans (Nat.fromBits_toBits l)
  have state : nativeTrialDecodeState D (readNatField (raw D w t c) (2+w) w)=some (viewMeta c).state := by
    rw [take hq h.state,nativeTrialDecodeState,dite_eq_left c.state.isLt]
    rfl
  have tag : readNatField (raw D w t c) 0 2=1 := rfl
  unfold decodeTrialBits
  rw [ite_eq_right (not_ne_iff.mpr (raw_len _ _ _ _))]
  dsimp only
  rw [tag]
  simp only [state,Bind.bind,Option.bind]
  change some (Trial.closure (readNatField (raw D w t c) 2 w)
    ⟨c.state,readNatField (raw D w t c) (2+2*w) w,readNatField (raw D w t c) (2+3*w) w,
      readNatField (raw D w t c) (2+4*w) w⟩
    (initialAddr w (raw D w t c)) (closureOldAddressed w (raw D w t c))) = _
  have e₀ : readNatField (raw D w t c) 2 w=t := take ht (fitsBinary h.clock)
  have e₁ : readNatField (raw D w t c) (2+2*w) w=c.input.head := take hi (fitsBinary h.inp)
  have e₂ : readNatField (raw D w t c) (2+3*w) w=(c.work 0).head := take hw (fitsBinary h.work)
  have e₃ : readNatField (raw D w t c) (2+4*w) w=c.output.head := take ho (fitsBinary h.out)
  rw [e₀,e₁,e₂,e₃,raw_addresses,raw_values]
  rfl

theorem prefixWidth (D : TMDesc) : rawStepPrefixWidth (encodeDesc D) = D.w := by
  simpa only [List.append_nil] using rawStepPrefixWidth_exact D []

theorem advance_exact (h : Fits D w t c) (wf : D.WF) (pad : ℕ)
    (input : c.input.cells = (Tape.init ((encodeDesc D ++ List.replicate pad false).map Γ.ofBool)).cells)
    (step : D.toTM.step c = some u) :
    advance w (encodeDesc D) (encodeDesc D ++ List.replicate pad false).length.bits
      (snapshot D w t c) = snapshot D w (t+1) u := by
  have dec := decode h
  have update := exactLocalStep step input
  have newMeta : nextMeta D.toTM (Tape.init ((encodeDesc D ++ List.replicate pad false).map Γ.ofBool)).cells
      (viewMeta c) (old D w c (.inr false)) (old D w c (.inr true)) = viewMeta u := update.2.1.symm
  have val (i : Fin (slots w)) :
      nextCell D.toTM (Tape.init ((encodeDesc D ++ List.replicate pad false).map Γ.ofBool)).cells
        (viewMeta c) (old D w c (.inr false)) (old D w c (.inr true)) (addr w i)
        (old D w c (.inl i)) = viewCell u (addr w i) := (update.2.2 _).symm
  unfold advance
  dsimp only
  rw [spell h,prefixWidth,virtualStepAction_exact,←stepSuccessorLiteral,
    stepSuccessorLiteral_exact D _ _ _ _ _ h.wide.le wf dec]
  simp only [closureSuccessorPayload,closureNextRecord,raw_addresses,raw_values,newMeta,val,
    copied_addr_encoding D w t _ _ _ _ dec]
  unfold snapshot values layout
  rw [rangeBlocks,rangeBlocks]
  rfl

end
end CoastlineQ.Own.ControlLang
#print axioms CoastlineQ.Own.ControlLang.decode
#print axioms CoastlineQ.Own.ControlLang.advance_exact
