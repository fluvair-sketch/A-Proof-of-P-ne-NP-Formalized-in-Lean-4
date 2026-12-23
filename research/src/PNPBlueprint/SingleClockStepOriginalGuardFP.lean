import PNPBlueprint.SingleClockStepKeepLiteralFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

theorem nativeStepWordEq_FP {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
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


private def oldAddrValueGuard (a : Writable) : Nat := match a with
  | .work h => h
  | .out h => h

private theorem oldAddrWordGuard_inj (w : Nat) (x y : Writable)
    (hx : oldAddrValueGuard x < 2^w) (hy : oldAddrValueGuard y < 2^w) :
    keepAddressBits w x=keepAddressBits w y ↔ x=y := by
  constructor
  · intro h
    cases x <;> cases y <;> simp only [keepAddressBits,List.cons.injEq] at h
    · simp only [oldAddrValueGuard] at hx hy
      congr 1
      have q := congrArg Nat.fromBits h.2
      simpa only [Nat.fromBits_toBits hx,Nat.fromBits_toBits hy] using q
    · cases h.1
    · cases h.1
    · simp only [oldAddrValueGuard] at hx hy
      congr 1
      have q := congrArg Nat.fromBits h.2
      simpa only [Nat.fromBits_toBits hx,Nat.fromBits_toBits hy] using q
  · exact congrArg (keepAddressBits w)

private theorem oldAddrGuard_bound {k : Nat} (w : Nat) (row : List Bool)
    (s : Fin k ⊕ Bool) : oldAddrValueGuard (keepOldAddr w row s) < 2^w := by
  have hf (o : Nat) : readNatField row o w < 2^w := by
    unfold readNatField
    exact (Nat.fromBits_lt_pow_length _).trans_le
      (Nat.pow_le_pow_right (by decide) (by simp [List.length_take]))
  cases s with
  | inr b => cases b <;> exact hf _
  | inl i =>
    let o := 2+5*w+i.val*(w+1)
    cases h : row[o]?.getD false <;>
      simpa [oldAddrValueGuard,keepOldAddr,initialAddr,o,h] using hf (o+1)


def stepOldConsistent (w k : Nat) (row : List Bool) : Prop :=
  ∀ i < k+2, ∀ j < k+2,
    physicalKeepAddrBits w k row i = physicalKeepAddrBits w k row j →
      physicalKeepValueBits w k row i = physicalKeepValueBits w k row j

theorem stepOldConsistent_FP {W K : List Bool → ℕ} {row : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hr : row ∈ FP) :
    FPPred (fun z => stepOldConsistent (W z) (K z) (row z)) := by
  have hrow := mem_FP_comp pairFst_mem_FP (mem_FP_comp pairFst_mem_FP hr)
  have hi := UnaryFn.index.lift
  have hj := UnaryFn.index
  have aa := physicalKeepAddrBits_mem_FP hw.lift.lift hk.lift.lift hi hrow
  have ab := physicalKeepAddrBits_mem_FP hw.lift.lift hk.lift.lift hj hrow
  have va := physicalKeepValueBits_mem_FP hw.lift.lift hk.lift.lift hi hrow
  have vb := physicalKeepValueBits_mem_FP hw.lift.lift hk.lift.lift hj hrow
  have hp := (nativeStepWordEq_FP aa ab).not.or (nativeStepWordEq_FP va vb)
  have bound := hk.add (UnaryFn.const 2)
  apply ((hp.forall_lt bound.lift).forall_lt bound).of_iff
  intro z
  simp only [stepOldConsistent,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  constructor
  · intro h i hi j hj e
    exact (h i hi j hj).resolve_left (fun he => he e)
  · intro h i hi j hj
    by_cases e : physicalKeepAddrBits (W z) (K z) (row z) i =
        physicalKeepAddrBits (W z) (K z) (row z) j
    · exact Or.inr (h i hi j hj e)
    · exact Or.inl e

private theorem initialBits_inj_guard (a b : Γ) :
    initialValueBits a=initialValueBits b ↔ a=b := by
  cases a <;> cases b <;> decide

theorem stepOldConsistent_exact {k w t : Nat} (D : TMDesc) (row : List Bool)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hs : decodeTrialBits w (nativeTrialDecodeState D) row = some (.closure t m a v)) :
    stepOldConsistent w k row ↔ consistentB (extendAddr m a) v = true := by
  have hlen : row.length=trialBitLength k w := by
    by_contra h
    simp [decodeTrialBits,h] at hs
  obtain ⟨ha,hv⟩ := keepOldAddr_exact D w t row m a v hs
  have A (i j : Fin (k+2)) :
      physicalKeepAddrBits w k row i.val=physicalKeepAddrBits w k row j.val ↔
        extendAddr m a (slot i) = extendAddr m a (slot j) := by
    rw [physicalKeepAddrBits_exact w row hlen i,physicalKeepAddrBits_exact w row hlen j]
    rw [oldAddrWordGuard_inj _ _ _ (oldAddrGuard_bound w row _) (oldAddrGuard_bound w row _),ha]
  have V (i j : Fin (k+2)) :
      physicalKeepValueBits w k row i.val=physicalKeepValueBits w k row j.val ↔ v (slot i)=v (slot j) := by
    rw [physicalKeepValueBits_exact w row hlen i,physicalKeepValueBits_exact w row hlen j,hv,
      initialBits_inj_guard]
  rw [consistentB_correct]
  constructor
  · intro h i j he
    have hA : extendAddr m a (slot (index i)) = extendAddr m a (slot (index j)) := by
      simpa only [slot_index] using he
    have hp := h (index i).val (index i).isLt (index j).val (index j).isLt
      ((A (index i) (index j)).mpr hA)
    simpa only [slot_index] using (V (index i) (index j)).mp hp
  · intro h i hi j hj he
    exact (V ⟨i,hi⟩ ⟨j,hj⟩).mpr (h _ _ ((A ⟨i,hi⟩ ⟨j,hj⟩).mp he))


/-- Big-endian comparison by an actual first differing bit, never by
converting the decoded value to unary. -/
def nativeBinaryLess (a b : List Bool) : Prop :=
  a.length=b.length ∧ ∃ i < a.length,
    a[i]?.getD false ≠ true ∧ b[i]?.getD false=true ∧ a.take i=b.take i

theorem nativeBinaryLess_FP {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred (fun z => nativeBinaryLess (a z) (b z)) := by
  have a0 := mem_FP_comp pairFst_mem_FP ha
  have b0 := mem_FP_comp pairFst_mem_FP hb
  have ai := FPPred.getBit a0 UnaryFn.index
  have bi := FPPred.getBit b0 UnaryFn.index
  have tp := nativeStepWordEq_FP (take_mem_FP a0 UnaryFn.index) (take_mem_FP b0 UnaryFn.index)
  have hh := (FPPred.eq (UnaryFn.length ha) (UnaryFn.length hb)).and
    ((ai.not.and (bi.and tp)).exists_lt (UnaryFn.length ha))
  apply hh.of_iff
  intro z
  simp [nativeBinaryLess,Function.comp_apply]

private theorem nativeLex_value (a b : List Bool) (h : a.length=b.length) :
    a.lex b (fun a b => !a && b) = true ↔ Nat.fromBits a < Nat.fromBits b := by
  induction a generalizing b with
  | nil =>
    cases b
    · simp [List.lex,Nat.fromBits]
    · simp at h
  | cons c cs ih =>
    cases b with
    | nil => simp at h
    | cons d ds =>
      have he : cs.length=ds.length := Nat.succ.inj h
      have hc := Nat.fromBits_lt_pow_length cs
      have hd : Nat.fromBits ds < 2^cs.length := by rw [he]; exact Nat.fromBits_lt_pow_length ds
      have hp := Nat.two_pow_pos cs.length
      cases c <;> cases d <;> simp [List.cons_lex_cons,Nat.fromBits,ih _ he,← he] <;> omega

theorem nativeBinaryLess_exact (a b : List Bool) :
    nativeBinaryLess a b ↔ a.length=b.length ∧ Nat.fromBits a < Nat.fromBits b := by
  by_cases h : a.length=b.length
  · simp only [nativeBinaryLess,h,true_and,← nativeLex_value _ _ h,List.lex_eq_true_iff_exists,
      Nat.lt_irrefl,and_false,false_or]
    constructor
    · rintro ⟨i,hi,ha,hb,ht⟩
      have hi' : i < b.length := by omega
      have hia : i < a.length := by omega
      refine ⟨i,hi,hi',?_,?_⟩
      · intro j hj
        have hj1 := Nat.lt_trans hj hia
        have hj2 := Nat.lt_trans hj hi'
        have H := congrArg (fun l : List Bool => l[j]?) ht
        rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj,
          List.getElem?_eq_getElem hj1,List.getElem?_eq_getElem hj2,Option.some.injEq] at H
        simpa using H
      · rw [List.getElem?_eq_getElem hia,Option.getD_some] at ha
        rw [List.getElem?_eq_getElem hi',Option.getD_some] at hb
        simp [ha,hb]
    · rintro ⟨i,hi,hi',hpre,hbit⟩
      have hia : i < a.length := by omega
      have hp : (a.take i).length=i := by simp [List.length_take, Nat.min_eq_left hia.le]
      have hp' : (b.take i).length=i := by simp [List.length_take, Nat.min_eq_left hi'.le]
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at hbit
      refine ⟨i,hi,?_,?_,?_⟩
      · rw [List.getElem?_eq_getElem hia,Option.getD_some,hbit.1]
        decide
      · rw [List.getElem?_eq_getElem hi',Option.getD_some,hbit.2]
      · apply List.ext_get (hp.trans hp'.symm)
        intro j hj hj'
        have hj0 : j < i := by simpa only [hp] using hj
        change (a.take i)[j] = (b.take i)[j]
        simpa only [List.getElem_take,beq_iff_eq] using hpre j hj0
  · simp [nativeBinaryLess,h]

#print axioms stepOldConsistent_FP
#print axioms stepOldConsistent_exact
#print axioms nativeBinaryLess_FP
#print axioms nativeBinaryLess_exact
end PNPBlueprint.FixedAlternation.NativeSafety
