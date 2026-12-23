import PNPBlueprint.SingleClockNativeInitGuardedFP

/-! Direct fixed-width FP projection of the genuine STEP keep circuit
query. The original two omitted indices are charged unary naturals.
Borrowed head addresses come from the old row itself; projections never
decode large numerical addresses into unary strings. -/
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

def slotSlice (row : List Bool) (p w : ℕ) := (row.drop p).take w

def physicalKeepAddrBits (w k : ℕ) (row : List Bool) (i : ℕ) : List Bool :=
  if i<k then slotSlice row (2+5*w+i*(w+1)) (w+1)
  else if i=k then false :: slotSlice row (2+3*w) w
  else true :: slotSlice row (2+4*w) w

def physicalKeepValueBits (w k : ℕ) (row : List Bool) (i : ℕ) : List Bool :=
  slotSlice row (2+5*w+k*(w+1)+2*i) 2

def keepPairLiteral (w k p q : ℕ) (row : List Bool) : List Bool :=
  keepKnownHeader w row ++
    (List.range k).flatMap (fun i => physicalKeepAddrBits w k row (skipTwoRaw p q i)) ++
    (List.range k).flatMap (fun i => physicalKeepValueBits w k row (skipTwoRaw p q i))

theorem skipTwoRaw_unary {P Q I : List Bool → ℕ}
    (hP : UnaryFn P) (hQ : UnaryFn Q) (hI : UnaryFn I) :
    UnaryFn (fun z => skipTwoRaw (P z) (Q z) (I z)) :=
  (hI.ite (FPPred.lt hI hP) ((hI.add (UnaryFn.const 1)).ite
    (FPPred.lt (hI.add (UnaryFn.const 1)) hQ) (hI.add (UnaryFn.const 2))))

theorem slotSlice_mem_FP {row : List Bool → List Bool} {P W : List Bool → ℕ}
    (hr : row ∈ FP) (hP : UnaryFn P) (hW : UnaryFn W) :
    (fun z => slotSlice (row z) (P z) (W z)) ∈ FP :=
  take_mem_FP (drop_mem_FP hr hP) hW

theorem physicalKeepAddrBits_mem_FP {W K I : List Bool → ℕ} {row : List Bool → List Bool}
    (hW : UnaryFn W) (hK : UnaryFn K) (hI : UnaryFn I) (hr : row ∈ FP) :
    (fun z => physicalKeepAddrBits (W z) (K z) (row z) (I z)) ∈ FP := by
  let addw := hW.add (UnaryFn.const 1)
  let data := ((UnaryFn.const 2).add ((UnaryFn.const 5).mul hW)).add (hI.mul addw)
  have headI (a : ℕ) : UnaryFn (fun z => 2+a*W z) :=
    (UnaryFn.const 2).add ((UnaryFn.const a).mul hW)
  exact (FPPred.lt hI hK).ite_mem_FP (slotSlice_mem_FP hr data addw)
    ((FPPred.eq hI hK).ite_mem_FP
      (mem_FP_comp (slotSlice_mem_FP hr (headI 3) hW) (Cobham.cons_mem_FP false))
      (mem_FP_comp (slotSlice_mem_FP hr (headI 4) hW) (Cobham.cons_mem_FP true)))

theorem physicalKeepValueBits_mem_FP {W K I : List Bool → ℕ} {row : List Bool → List Bool}
    (hW : UnaryFn W) (hK : UnaryFn K) (hI : UnaryFn I) (hr : row ∈ FP) :
    (fun z => physicalKeepValueBits (W z) (K z) (row z) (I z)) ∈ FP :=
  slotSlice_mem_FP hr
    ((((UnaryFn.const 2).add ((UnaryFn.const 5).mul hW)).add
      (hK.mul (hW.add (UnaryFn.const 1)))).add ((UnaryFn.const 2).mul hI))
    (UnaryFn.const 2)

theorem keepPairLiteral_mem_FP {W K P Q : List Bool → ℕ} {row : List Bool → List Bool}
    (hW : UnaryFn W) (hK : UnaryFn K) (hP : UnaryFn P) (hQ : UnaryFn Q) (hr : row ∈ FP) :
    (fun z => keepPairLiteral (W z) (K z) (P z) (Q z) (row z)) ∈ FP := by
  have hs := skipTwoRaw_unary hP.lift hQ.lift UnaryFn.index
  have ra := physicalKeepAddrBits_mem_FP hW.lift hK.lift hs (mem_FP_comp pairFst_mem_FP hr)
  have rv := physicalKeepValueBits_mem_FP hW.lift hK.lift hs (mem_FP_comp pairFst_mem_FP hr)
  have ap := flatMap_range_mem_FP ra hK.mem_FP
  have vp := flatMap_range_mem_FP rv hK.mem_FP
  simp only [List.length_replicate,Function.comp_apply,pairFst_pair,pairSnd_pair] at ap vp
  exact Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (slotSlice_mem_FP hr (UnaryFn.const 2) ((UnaryFn.const 5).mul hW)) ap) vp

private theorem slice_fromBits_exact (row : List Bool) (p w : ℕ)
    (h : p+w≤row.length) :
    Nat.toBits w (readNatField row p w) = slotSlice row p w := by
  have hl : (slotSlice row p w).length = w := by
    simp [slotSlice,List.length_take,List.length_drop,Nat.min_eq_left (by omega : w ≤ row.length-p)]
  change Nat.toBits w (Nat.fromBits (slotSlice row p w)) = _
  simpa only [hl] using Nat.toBits_fromBits (slotSlice row p w)

theorem physicalKeepAddrBits_exact {k : ℕ} (w : ℕ) (row : List Bool)
    (hlen : row.length = trialBitLength k w) (i : Fin (k+2)) :
    physicalKeepAddrBits w k row i.val =
      keepAddressBits w (keepOldAddr w row (slot i)) := by
  have he : 2+5*w+k*(w+1)≤row.length := by unfold trialBitLength at hlen; omega
  by_cases hi : i.val<k
  · simp only [physicalKeepAddrBits,hi,if_true,slot,dif_pos,
      keepOldAddr,decoded_addr_slice w row _ he,slotSlice]
  · have hiI := i.isLt
    by_cases hz : i.val=k
    · have hz' : ¬ i.val=k+1 := by omega
      have sl : slot i = (.inr false : Fin k ⊕ Bool) := by simp [slot,hi,hz']
      rw [sl]
      simp [physicalKeepAddrBits,hi,hz,keepOldAddr,keepAddressBits,
        slice_fromBits_exact row (2+3*w) w (by omega)]
    · have hs : i.val=k+1 := by omega
      have sl : slot i = (.inr true : Fin k ⊕ Bool) := by simp [slot,hi,hs]
      rw [sl]
      simp [physicalKeepAddrBits,hi,hz,hs,keepOldAddr,keepAddressBits,
        slice_fromBits_exact row (2+4*w) w (by omega)]

private theorem symbol_bits_exact (row : List Bool) (o : ℕ) (h : o+2≤row.length) :
    initialValueBits (closureOldSymbol row o) = slotSlice row o 2 := by
  rw [← slice_fromBits_exact row o 2 h]
  have vv : readNatField row o 2 < 4 := by
    unfold readNatField
    exact (Nat.fromBits_lt_pow_length _).trans_le (by
      have hL : ((row.drop o).take 2).length ≤ 2 := by simp [List.length_take]
      exact Nat.pow_le_pow_right (by decide) hL)
  unfold closureOldSymbol
  have cases4 : readNatField row o 2 = 0 ∨ readNatField row o 2 = 1 ∨
      readNatField row o 2 = 2 ∨ readNatField row o 2 = 3 := by omega
  rcases cases4 with h0|h1|h2|h3
  · rw [h0] <;> rfl
  · rw [h1] <;> rfl
  · rw [h2] <;> rfl
  · rw [h3] <;> rfl

theorem physicalKeepValueBits_exact {k : ℕ} (w : ℕ) (row : List Bool)
    (hlen : row.length = trialBitLength k w) (i : Fin (k+2)) :
    physicalKeepValueBits w k row i.val = initialValueBits (closureOldAddressed w row (slot i)) := by
  unfold physicalKeepValueBits closureOldAddressed
  rw [rowIndex_slot]
  apply (symbol_bits_exact _ _ ?_).symm
  unfold trialBitLength at hlen
  have := i.isLt
  omega

private theorem keep_flatMap_ofFn {A : Type} (k : Nat) (F : Nat → List A) :
    (List.range k).flatMap F = (List.ofFn fun i : Fin k => F i.val).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.ofFn_succ',List.concat_eq_append,List.flatten_append,ih]
    simp

theorem keepPairLiteral_exact {k : ℕ} (w : ℕ) (row : List Bool) (p q : Fin (k+2))
    (hlen : row.length = trialBitLength k w) :
    keepPairLiteral w k p.val q.val row =
      keepRawQuery w row (fun i => slot (skipTwo p q i)) := by
  unfold keepPairLiteral keepRawQuery keepTypedQuery
  rw [keep_flatMap_ofFn,keep_flatMap_ofFn]
  have A (i : Fin k) :
      physicalKeepAddrBits w k row (skipTwoRaw p.val q.val i.val) =
        keepAddressBits w (keepOldAddr w row (slot (skipTwo p q i))) :=
    physicalKeepAddrBits_exact w row hlen (skipTwo p q i)
  have V (i : Fin k) :
      physicalKeepValueBits w k row (skipTwoRaw p.val q.val i.val) =
        initialValueBits (closureOldAddressed w row (slot (skipTwo p q i))) :=
    physicalKeepValueBits_exact w row hlen (skipTwo p q i)
  simp only [A,V]

#print axioms keepPairLiteral_mem_FP
#print axioms keepPairLiteral_exact
end PNPBlueprint.FixedAlternation.NativeSafety