import PNPBlueprint.SingleClockRawStepPrefixFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode Cobham

def stepDescCutProbe (z : List Bool) : List Bool :=
  let x := pairFst (pairFst z)
  let u := (pairSnd (pairFst z)).length
  let i := (pairSnd z).length
  [x[nativeEntryStart u i]?.getD false].filter id

theorem stepDescCutProbe_mem_FP : stepDescCutProbe ∈ FP := by
  let hu := UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  let hi := UnaryFn.length pairSnd_mem_FP
  let c := UnaryFn.const
  have hp : UnaryFn (fun z => nativeEntryStart ((pairSnd (pairFst z)).length) (pairSnd z).length) :=
    (c 2).mul ((((c 2).mul hu).add (c 2)).add (hi.mul (((c 2).mul hu).add (c 17))))
  have hb := FPPred.getBit (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) hp
  refine mem_FP_of_eq (hb.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [])) ?_
  intro z
  unfold stepDescCutProbe
  cases e : (pairFst (pairFst z))[nativeEntryStart ((pairSnd (pairFst z)).length) (pairSnd z).length]?.getD false
  all_goals simp [e]

def stepDescCutCount (x : List Bool) : Nat :=
  (findFirst stepDescCutProbe (pair (List.replicate x.length true)
    (pair x (List.replicate (rawStepPrefixWidth x) true)))).length

theorem stepDescCutCount_unary {x : List Bool → List Bool} (hx : x ∈ FP) :
    UnaryFn (fun z => stepDescCutCount (x z)) :=
  UnaryFn.length (mem_FP_comp (Cobham.pairFn_mem_FP (UnaryFn.length hx).mem_FP
    (Cobham.pairFn_mem_FP hx ((rawStepPrefixWidth_unary hx).replicate_mem_FP true)))
    (findFirst_mem_FP stepDescCutProbe_mem_FP))

def stepDescCutLength (x : List Bool) : Nat :=
  nativeEntryStart (rawStepPrefixWidth x) (stepDescCutCount x) + 2

theorem stepDescCutLength_unary {x : List Bool → List Bool} (hx : x ∈ FP) :
    UnaryFn (fun z => stepDescCutLength (x z)) := by
  let hu := rawStepPrefixWidth_unary hx
  let hi := stepDescCutCount_unary hx
  let c := UnaryFn.const
  exact ((c 2).mul ((((c 2).mul hu).add (c 2)).add (hi.mul (((c 2).mul hu).add (c 17))))).add (c 2)

def stepDescPrefix (x : List Bool) : List Bool := x.take (stepDescCutLength x)
def stepDescSuffix (x : List Bool) : List Bool := x.drop (stepDescCutLength x)

theorem stepDescPrefix_mem_FP : stepDescPrefix ∈ FP :=
  take_mem_FP id_mem_FP (stepDescCutLength_unary id_mem_FP)

theorem stepDescSuffix_mem_FP : stepDescSuffix ∈ FP :=
  drop_mem_FP id_mem_FP (stepDescCutLength_unary id_mem_FP)

private theorem cutEncodeLen (ss : List Γw) : (ss.flatMap Γw.encode).length = 2*ss.length := by
  induction ss with
  | nil => simp
  | cons h t ih => simp [List.flatMap_cons,Γw.length_encode,ih]; omega

private theorem cutTableLen (u : Nat) (es : List DescEntry) :
    (es.flatMap fun e => e.syms u ++ [Γw.blank]).length = es.length*(2*u+17) := by
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.flatMap_cons,List.length_append,DescEntry.syms_length,List.length_cons,
      List.length_nil,ih]
    rw [Nat.add_mul,Nat.one_mul]
    omega

private theorem cutTableMarker (u : Nat) (es : List DescEntry) (i : Nat) (junk : List Bool)
    (hi : i ≤ es.length) :
    ((((es.flatMap fun e => e.syms u ++ [Γw.blank]) ++ [Γw.blank]).flatMap Γw.encode) ++ junk)[2*(i*(2*u+17))]?.getD false = decide (i=es.length) := by
  induction es generalizing i with
  | nil =>
    have e : i=0 := by simpa using hi
    subst i
    simp [Γw.encode,List.flatMap_cons]
  | cons e es ih =>
    have he : e.syms u ≠ [] := desc_native_row_nonempty e u
    have hs : ∃ s rest, e.syms u = s::rest ∧ s ≠ Γw.blank := by
      cases eh : e.syms u with
      | nil => contradiction
      | cons s rest =>
        exact ⟨s,rest,rfl,DescEntry.syms_ne_blank (by rw [eh]; simp)⟩
    simp only [List.flatMap_cons,List.flatMap_append,List.append_assoc]
    cases i with
    | zero =>
      obtain ⟨s,rest,eh,hs⟩ := hs
      rw [eh]
      cases s <;> simp_all [Γw.encode,List.flatMap_cons]
    | succ i =>
      have hlen : ((e.syms u).flatMap Γw.encode ++ Γw.blank.encode).length = 2*(2*u+17) := by
        simp [cutEncodeLen,Γw.length_encode,DescEntry.syms_length]
        omega
      rw [← List.append_assoc]
      rw [show 2*((i+1)*(2*u+17)) =
        ((e.syms u).flatMap Γw.encode ++ Γw.blank.encode).length + 2*(i*(2*u+17)) by
        rw [hlen]; ring]
      simp only [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      simpa only [List.length_cons,Nat.add_one_inj,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.nil_append,List.append_nil,List.append_assoc] using ih i (by simpa using hi)

theorem stepDescCutLiteral (D : TMDesc) (junk : List Bool) :
    stepDescCutLength (encodeDesc D ++ junk) = (encodeDesc D).length := by
  let x := encodeDesc D ++ junk
  let u := D.w
  let n := D.entries.length
  let front := (bitsToSyms (Nat.toBits u D.qstart) ++ [Γw.blank] ++
    bitsToSyms (Nat.toBits u D.qhalt) ++ [Γw.blank]).flatMap Γw.encode
  let table := ((D.entries.flatMap fun e => e.syms u ++ [Γw.blank]) ++ [Γw.blank]).flatMap Γw.encode
  have hraw : encodeDesc D = front ++ table := by
    simp [front,table,u,encodeDesc,TMDesc.syms,List.flatMap_append,List.append_assoc]
  have hf : front.length = 2*(2*u+2) := by
    unfold front
    rw [cutEncodeLen]
    simp only [List.length_append,List.length_cons,List.length_nil,bitsToSyms_length,Nat.length_toBits]
    omega
  have ht : table.length = 2*(n*(2*u+17)+1) := by
    unfold table n
    rw [cutEncodeLen,List.length_append,cutTableLen]
    rfl
  have habi : ∀ i ≤ n, x[nativeEntryStart u i]?.getD false = decide (i=n) := by
    intro i hi
    change (encodeDesc D ++ junk)[nativeEntryStart u i]?.getD false = _
    rw [hraw,List.append_assoc,show nativeEntryStart u i = front.length+2*(i*(2*u+17)) by
      rw [hf,nativeEntryStart,Nat.mul_add]]
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact cutTableMarker u D.entries i junk hi
  have hn : n < x.length := by
    change n < (encodeDesc D ++ junk).length
    rw [hraw,List.length_append,List.length_append,hf,ht]
    have hm : n ≤ n*(2*u+17) := by
      simpa using Nat.mul_le_mul_left n (by omega : 1 ≤ 2*u+17)
    omega
  have hp (i : Nat) (hi : i ≤ n) :
      (stepDescCutProbe (pair (pair x (List.replicate u true)) (List.replicate i true))).length =
        if i=n then 1 else 0 := by
    simp only [stepDescCutProbe,pairFst_pair,pairSnd_pair,List.length_replicate,habi i hi]
    by_cases h : i=n <;> simp [h]
  have hw : rawStepPrefixWidth x = u := rawStepPrefixWidth_exact D junk
  have hc : stepDescCutCount x = n := by
    unfold stepDescCutCount
    rw [hw]
    exact length_findFirst_eq hn (by simp [hp]) (fun i hi => by simp [hp i hi.le,Nat.ne_of_lt hi])
  change stepDescCutLength x = _
  unfold stepDescCutLength
  rw [hw,hc,hraw,List.length_append,hf,ht]
  unfold nativeEntryStart
  omega

theorem stepDescPrefixSuffix_exact (D : TMDesc) (junk : List Bool) :
    stepDescPrefix (encodeDesc D ++ junk) = encodeDesc D ∧
    stepDescSuffix (encodeDesc D ++ junk) = junk := by
  simp [stepDescPrefix,stepDescSuffix,stepDescCutLiteral,List.take_left,List.drop_left]

/-- Entire STEP component without supplied descriptor length, bytes, state
width, or junk split. It accepts only the existing paid width and code. -/
noncomputable def rawStepWholePrefixComponent (w k : Nat)
    (code deadline x row : List Bool) : List Bool :=
  rawStepPrefixComponent w k code (stepDescPrefix x) deadline x row

theorem rawStepWholePrefixComponent_mem_FP {W K : List Bool → Nat}
    {code deadline x row : List Bool → List Bool} (hw : UnaryFn W) (hk : UnaryFn K)
    (hc : code ∈ FP) (hd : deadline ∈ FP) (hx : x ∈ FP) (hr : row ∈ FP) :
    (fun z => rawStepWholePrefixComponent (W z) (K z)
      (code z) (deadline z) (x z) (row z)) ∈ FP :=
  rawStepPrefixComponent_mem_FP hw hk hc (mem_FP_comp hx stepDescPrefix_mem_FP) hd hx hr

theorem rawStepWholePrefixComponent_exact (D : TMDesc) (w k d : Nat) (row : List Bool)
    (code : RawCircuit) (junk : List Bool) (hwu : D.w ≤ w) (wf : D.WF) (hd : d < 2^w) :
    rawStepWholePrefixComponent w k code.encode (Nat.toBits w d) (encodeDesc D ++ junk) row =
      match decodeTrialBits (k:=k) w (nativeTrialDecodeState D) row with
      | some (.closure t m _ _) => [closureGuardedRawCircuit (k:=k) D
          (encodeDesc D ++ junk) row w d t m code]
      | _ => [true] := by
  unfold rawStepWholePrefixComponent
  rw [(stepDescPrefixSuffix_exact D junk).1]
  exact rawStepPrefixComponent_exact D w k d row code junk hwu wf hd

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.stepDescCutLength_unary
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.stepDescCutLiteral
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.stepDescPrefix_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.stepDescSuffix_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.stepDescPrefixSuffix_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawStepWholePrefixComponent_mem_FP
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.rawStepWholePrefixComponent_exact
