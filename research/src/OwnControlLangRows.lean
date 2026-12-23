import OwnControlLangFP

/-! Layout of the complete writable table. The first w addresses are
work cells 0 through w-1 and the next w are output cells 0 through w-1.
Two extra slot values are read from this very table at the current heads. -/
namespace CoastlineQ.Own.ControlLang
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section

variable {D : TMDesc} {w t i : ℕ}

theorem rangeBlocks (f : ℕ → Bits) (n : ℕ) :
    (List.range n).flatMap f = (List.ofFn (fun j : Fin n => f j.val)).flatten := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
      List.ofFn_succ,List.flatten_cons,ih]
    rfl

theorem blocksLen (f : ℕ → Bits) (d : ℕ) (size : ∀ i, (f i).length=d) (n : ℕ) :
    ((List.range n).flatMap f).length = n*d := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,size,Nat.succ_mul]

theorem blockAt (f : ℕ → Bits) (d : ℕ) (size : ∀ i, (f i).length=d)
    {n i : ℕ} (l : i<n) :
    ∃ tail, ((List.range n).flatMap f).drop (i*d) = f i ++ tail := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt|rfl
    · obtain ⟨a,h⟩ := ih lt
      refine ⟨a ++ f n,?_⟩
      rw [List.drop_append_of_le_length
        ((Nat.mul_le_mul_right d lt.le).trans_eq (blocksLen f d size n).symm),h,List.append_assoc]
    · exact ⟨[],by rw [List.drop_left' (blocksLen f d size _),List.append_nil]⟩

theorem address_len (w i : ℕ) : (keepAddressBits w (address w i)).length=w+1 := by
  cases address w i <;> simp [keepAddressBits,Nat.length_toBits]

theorem layout_len (w : ℕ) : (layout w).length=slots w*(w+1) :=
  blocksLen _ _ (address_len w) _

theorem symbol_len (a : Γ) : (initialValueBits a).length=2 := by cases a <;> rfl

def values (w : ℕ) (cells : Writable → Γ) :=
  (List.range (slots w)).flatMap fun i => initialValueBits (cells (address w i))

theorem values_len (w : ℕ) (cells : Writable → Γ) : (values w cells).length=slots w*2 :=
  blocksLen (fun i => initialValueBits (cells (address w i))) 2 (fun _ => symbol_len _) _

def snapshot (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) :=
  typedInvHeader D w t (viewMeta c) ++ layout w ++ values w (viewCell c)

theorem header_len (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) :
    (typedInvHeader D w t (viewMeta c)).length=5*w := by
  simp only [typedInvHeader,List.length_append,Nat.length_toBits]
  omega

theorem snapshot_len (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) :
    (snapshot D w t c).length=width w := by
  rw [snapshot,List.length_append,List.length_append,header_len,layout_len,values_len,width]

theorem fetch_snapshot (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) {i : ℕ}
    (lt : i<slots w) :
    fetch w (snapshot D w t c) i = initialValueBits (viewCell c (address w i)) := by
  have pre : (typedInvHeader D w t (viewMeta c) ++ layout w).length =
      5*w+slots w*(w+1) := by rw [List.length_append,header_len,layout_len]
  obtain ⟨tail,drop⟩ := blockAt (fun j => initialValueBits (viewCell c (address w j))) 2
    (fun _ => symbol_len _) lt
  rw [fetch,slotSlice,snapshot,Nat.mul_comm 2 i,←List.drop_drop,List.drop_left' pre,values,drop]
  exact List.take_left' (symbol_len _)

theorem readField (pre rest : Bits) (p w n : ℕ) (lp : pre.length = p) :
    slotSlice (pre ++ Nat.toBits w n ++ rest) p w = Nat.toBits w n := by
  rw [slotSlice,List.append_assoc,List.drop_left' lp,List.take_left' (Nat.length_toBits _ _)]

theorem readHeader (base rest : Bits) (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) :
    let y := base ++ typedInvHeader D w t (viewMeta c) ++ rest
    slotSlice y base.length w = Nat.toBits w t ∧
    slotSlice y (base.length+w) w = Nat.toBits w c.state.val ∧
    slotSlice y (base.length+2*w) w = Nat.toBits w c.input.head ∧
    slotSlice y (base.length+3*w) w = Nat.toBits w (c.work 0).head ∧
    slotSlice y (base.length+4*w) w = Nat.toBits w c.output.head := by
  let a := Nat.toBits w t
  let b := Nat.toBits w c.state.val
  let d := Nat.toBits w c.input.head
  let e := Nat.toBits w (c.work 0).head
  let f := Nat.toBits w c.output.head
  have la : a.length=w := Nat.length_toBits _ _
  have lb : b.length=w := Nat.length_toBits _ _
  have ld : d.length=w := Nat.length_toBits _ _
  have le : e.length=w := Nat.length_toBits _ _
  have top : typedInvHeader D w t (viewMeta c) = a++b++d++e++f := rfl
  dsimp only
  rw [top]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [List.append_assoc,a] using readField base (b++d++e++f++rest) _ w t rfl
  · simpa only [List.append_assoc,b] using readField (base++a) (d++e++f++rest)
      (base.length+w) w c.state.val (by rw [List.length_append,la])
  · simpa only [List.append_assoc,d] using readField (base++a++b) (e++f++rest)
      (base.length+2*w) w c.input.head (by simp only [List.length_append,la,lb];omega)
  · simpa only [List.append_assoc,e] using readField (base++a++b++d) (f++rest)
      (base.length+3*w) w (c.work 0).head (by simp only [List.length_append,la,lb,ld];omega)
  · simpa only [List.append_assoc,f] using readField (base++a++b++d++e) rest
      (base.length+4*w) w c.output.head (by simp only [List.length_append,la,lb,ld,le];omega)

theorem snapshotFields (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) :
    let y := snapshot D w t c
    slotSlice y w w = Nat.toBits w c.state.val ∧
    slotSlice y (3*w) w = Nat.toBits w (c.work 0).head ∧
    slotSlice y (4*w) w = Nat.toBits w c.output.head := by
  have g := readHeader [] (layout w ++ values w (viewCell c)) D w t c
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at g
  simp only [snapshot,List.append_assoc]
  exact ⟨g.2.1,g.2.2.2.1,g.2.2.2.2⟩

structure Fits (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) : Prop where
  wide : D.w < w
  clock : t < w
  inp : c.input.head < w
  work : (c.work 0).head < w
  out : c.output.head < w

variable {c : Cfg 1 D.toTM.Q}

theorem Fits.state (h : Fits D w t c) : c.state.val < 2^w :=
  lt_of_le_of_lt (Nat.le_of_lt_succ c.state.isLt) (Nat.pow_lt_pow_right (by decide) h.wide)

theorem fitsBinary {n w : ℕ} (h : n<w) : n<2^w := h.trans Nat.lt_two_pow_self

theorem output_cell (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) (one : 1<w) :
    fetch w (snapshot D w t c) (w+1) = initialValueBits (c.output.cells 1) := by
  rw [fetch_snapshot D w t c (by unfold slots;omega),address,ite_eq_right (by omega),
    Nat.add_sub_cancel_left]
  rfl

theorem heads (h : Fits D w t c) :
    headAt w 3 (snapshot D w t c)=(c.work 0).head ∧
    headAt w 4 (snapshot D w t c)=c.output.head := by
  obtain ⟨_,a,b⟩ := snapshotFields D w t c
  rw [headAt,headAt,a,b,Nat.fromBits_toBits (fitsBinary h.work),Nat.fromBits_toBits (fitsBinary h.out),
    min_eq_left h.work.le,min_eq_left h.out.le]
  exact ⟨rfl,rfl⟩

def raw (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) :=
  [false,true] ++ typedInvHeader D w t (viewMeta c) ++ layout w ++ values w (viewCell c) ++
    initialValueBits (c.work 0).read ++ initialValueBits c.output.read

theorem spell (h : Fits D w t c) : instruction w (snapshot D w t c) = raw D w t c := by
  obtain ⟨a,b⟩ := heads h
  rw [instruction,a,b,fetch_snapshot D w t c (by unfold slots;have := h.work;omega),
    fetch_snapshot D w t c (by unfold slots;have := h.out;omega),address,ite_eq_left h.work,
    address,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
  simp only [raw,snapshot,List.append_assoc,viewCell,Tape.read]

theorem raw_len (D : TMDesc) (w t : ℕ) (c : Cfg 1 D.toTM.Q) :
    (raw D w t c).length=trialBitLength (slots w) w := by
  simp only [raw,List.length_append,List.length_cons,List.length_nil,
    header_len,layout_len,values_len,symbol_len,trialBitLength]
  omega

end
end CoastlineQ.Own.ControlLang
#print axioms CoastlineQ.Own.ControlLang.fetch_snapshot
#print axioms CoastlineQ.Own.ControlLang.spell
