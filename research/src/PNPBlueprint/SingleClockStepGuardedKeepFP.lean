import PNPBlueprint.SingleClockStepKeepLiteralFP
import Complexitylib.Circuits.Encoding.Internal.Codec

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

private theorem keepEqWordFP {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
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

def pairKeptAddressDistinct (w k p q : Nat) (row : List Bool) : Prop :=
  ∀ i < k, ∀ j < k, i = j ∨
    physicalKeepAddrBits w k row (skipTwoRaw p q i) ≠
      physicalKeepAddrBits w k row (skipTwoRaw p q j)

theorem pairKeptAddressDistinct_FP {W K P Q : List Bool → ℕ} {row : List Bool → List Bool}
    (hW : UnaryFn W) (hK : UnaryFn K) (hP : UnaryFn P) (hQ : UnaryFn Q) (hr : row ∈ FP) :
    FPPred (fun z => pairKeptAddressDistinct (W z) (K z) (P z) (Q z) (row z)) := by
  have hrs := mem_FP_comp pairFst_mem_FP (mem_FP_comp pairFst_mem_FP hr)
  have hi := UnaryFn.index.lift
  have hj := UnaryFn.index
  have ha := physicalKeepAddrBits_mem_FP hW.lift.lift hK.lift.lift
    (skipTwoRaw_unary hP.lift.lift hQ.lift.lift hi) hrs
  have hb := physicalKeepAddrBits_mem_FP hW.lift.lift hK.lift.lift
    (skipTwoRaw_unary hP.lift.lift hQ.lift.lift hj) hrs
  have hp := (FPPred.eq hi hj).or (keepEqWordFP ha hb).not
  apply ((hp.forall_lt hK.lift).forall_lt hK).of_iff
  intro z
  simp [pairKeptAddressDistinct]

noncomputable def guardedKeepPairCall (w k p q : Nat) (code row : List Bool) : List Bool :=
  @ite _ (pairKeptAddressDistinct w k p q row) (Classical.propDecidable _)
    [(strictCircuitResult (pair code (keepPairLiteral w k p q row))).head?.getD false]
    [true]

theorem guardedKeepPairCall_mem_FP {W K P Q : List Bool → ℕ}
    {code row : List Bool → List Bool} (hW : UnaryFn W) (hK : UnaryFn K)
    (hP : UnaryFn P) (hQ : UnaryFn Q) (hc : code ∈ FP) (hr : row ∈ FP) :
    (fun z => guardedKeepPairCall (W z) (K z) (P z) (Q z) (code z) (row z)) ∈ FP := by
  classical
  have he := mem_FP_comp
    (Cobham.pairFn_mem_FP hc (keepPairLiteral_mem_FP hW hK hP hQ hr))
    strictCircuitResult_mem_FP
  exact (pairKeptAddressDistinct_FP hW hK hP hQ hr).ite_mem_FP
    (mem_FP_of_eq (getBit_mem_FP he (UnaryFn.const 0)) (fun z => by
      dsimp only [Function.comp_apply]
      cases strictCircuitResult (pair (code z) (keepPairLiteral (W z) (K z) (P z) (Q z) (row z))) <;> rfl))
    (constFn_mem_FP [true])

private theorem oldKeepAddrBound {k : Nat} (w : Nat) (row : List Bool) (s : Fin k ⊕ Bool) :
    match keepOldAddr w row s with
    | .work h => h < 2^w
    | .out h => h < 2^w := by
  have hf (o : Nat) : readNatField row o w < 2^w := by
    unfold readNatField
    apply (Nat.fromBits_lt_pow_length _).trans_le
    exact Nat.pow_le_pow_right (by decide) (by simp [List.length_take])
  cases s with
  | inr b => cases b <;> exact hf _
  | inl i =>
    let o := 2+5*w+i.val*(w+1)
    cases h : row[o]?.getD false <;>
      simpa [keepOldAddr,initialAddr,o,h] using hf (o+1)

private theorem equalKeepAddr_of_word (w : Nat) (a b : Writable)
    (ha : match a with | .work h => h < 2^w | .out h => h < 2^w)
    (hb : match b with | .work h => h < 2^w | .out h => h < 2^w)
    (h : keepAddressBits w a = keepAddressBits w b) : a = b := by
  cases a <;> cases b <;> simp only [keepAddressBits,List.cons.injEq] at h
  · congr 1
    have hh := congrArg Nat.fromBits h.2
    simpa only [Nat.fromBits_toBits ha, Nat.fromBits_toBits hb] using hh
  · cases h.1
  · cases h.1
  · congr 1
    have hh := congrArg Nat.fromBits h.2
    simpa only [Nat.fromBits_toBits ha, Nat.fromBits_toBits hb] using hh

theorem pairKeptAddressDistinct_exact {k : Nat} (w : Nat) (row : List Bool)
    (p q : Fin (k+2)) (hlen : row.length = trialBitLength k w) :
    pairKeptAddressDistinct w k p.val q.val row ↔
      distinctB (fun i => keepOldAddr w row (slot (skipTwo p q i))) = true := by
  rw [distinctB_correct]
  have E (i j : Fin k) :
    physicalKeepAddrBits w k row (skipTwoRaw p.val q.val i.val) =
       physicalKeepAddrBits w k row (skipTwoRaw p.val q.val j.val) ↔
    keepOldAddr w row (slot (skipTwo p q i)) = keepOldAddr w row (slot (skipTwo p q j)) := by
    have iEq : physicalKeepAddrBits w k row (skipTwoRaw p.val q.val i.val) =
        keepAddressBits w (keepOldAddr w row (slot (skipTwo p q i))) :=
      physicalKeepAddrBits_exact w row hlen (skipTwo p q i)
    have jEq : physicalKeepAddrBits w k row (skipTwoRaw p.val q.val j.val) =
        keepAddressBits w (keepOldAddr w row (slot (skipTwo p q j))) :=
      physicalKeepAddrBits_exact w row hlen (skipTwo p q j)
    rw [iEq,jEq]
    exact ⟨equalKeepAddr_of_word _ _ _ (oldKeepAddrBound _ _ _) (oldKeepAddrBound _ _ _),
      congrArg (keepAddressBits w)⟩
  constructor
  · intro h i j he
    rcases h i.val i.isLt j.val j.isLt with heq|bad
    · exact Fin.ext heq
    · exact False.elim (bad ((E i j).mpr he))
  · intro h i hi j hj
    by_cases he : i=j
    · exact Or.inl he
    · exact Or.inr (fun e => he (congrArg Fin.val (h ((E ⟨i,hi⟩ ⟨j,hj⟩).mp e))))

theorem guardedKeepPairCall_exact {k : Nat} (w : Nat) (row : List Bool)
    (p q : Fin (k+2)) (code : RawCircuit) (hlen : row.length = trialBitLength k w) :
    guardedKeepPairCall w k p.val q.val code.encode row =
      [if distinctB (fun i => keepOldAddr w row (slot (skipTwo p q i))) then
        (code.eval? (keepRawQuery w row (fun i => slot (skipTwo p q i)))).getD false
      else true] := by
  unfold guardedKeepPairCall
  rw [propext (pairKeptAddressDistinct_exact w row p q hlen), keepPairLiteral_exact w row p q hlen,
      initStrictHead_exact]
  split <;> simp_all

#print axioms guardedKeepPairCall_mem_FP
#print axioms guardedKeepPairCall_exact

/-- The authoritative original omission loop, with each non-increasing pair
skipped and each actual query using the same raw circuit. -/
def allGuardedKeepPass (w k : Nat) (code row : List Bool) : Prop :=
  ∀ p < k+2, ∀ q < k+2, p < q →
    (guardedKeepPairCall w k p q code row).head?.getD false = true

theorem allGuardedKeepPass_FP {W K : List Bool → ℕ}
    {code row : List Bool → List Bool} (hW : UnaryFn W) (hK : UnaryFn K)
    (hc : code ∈ FP) (hr : row ∈ FP) :
    FPPred (fun z => allGuardedKeepPass (W z) (K z) (code z) (row z)) := by
  have hp := UnaryFn.index.lift
  have hq := UnaryFn.index
  have he := guardedKeepPairCall_mem_FP hW.lift.lift hK.lift.lift hp hq
      (mem_FP_comp pairFst_mem_FP (mem_FP_comp pairFst_mem_FP hc))
      (mem_FP_comp pairFst_mem_FP (mem_FP_comp pairFst_mem_FP hr))
  have ht := (FPPred.lt hp hq).not.or (FPPred.getBit he (UnaryFn.const 0))
  have hb := hK.add (UnaryFn.const 2)
  apply ((ht.forall_lt hb.lift).forall_lt hb).of_iff
  intro z
  simp only [allGuardedKeepPass, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate, List.head?_eq_getElem?]
  constructor
  · intro h p hp q hq hlt
    exact (h p hp q hq).resolve_left (fun f => f hlt)
  · intro h p hp q hq
    by_cases hpq : p < q
    · exact Or.inr (h p hp q hq hpq)
    · exact Or.inl hpq

theorem allGuardedKeepPass_exact {k : Nat} (w : Nat) (row : List Bool)
    (code : RawCircuit) (hlen : row.length = trialBitLength k w) :
    allGuardedKeepPass w k code.encode row ↔
      keepsByRawCircuit (k:=k) w row code = true := by
  unfold keepsByRawCircuit testAllKeep
  simp only [List.all_eq_true,List.mem_finRange, true_implies]
  constructor
  · intro h p q
    by_cases hpq : p < q
    · have h := h p.val p.isLt q.val q.isLt hpq
      rw [guardedKeepPairCall_exact w row p q code hlen] at h
      simpa [hpq] using h
    · simp [hpq]
  · intro h p hp q hq hpq
    let p' : Fin (k+2) := ⟨p,hp⟩
    let q' : Fin (k+2) := ⟨q,hq⟩
    have hpq' : p' < q' := hpq
    have h' := h p' q'
    change (guardedKeepPairCall w k p'.val q'.val code.encode row).head?.getD false = true
    rw [guardedKeepPairCall_exact w row p' q' code hlen]
    simpa [hpq'] using h'

#print axioms allGuardedKeepPass_FP
#print axioms allGuardedKeepPass_exact

end PNPBlueprint.FixedAlternation.NativeSafety
