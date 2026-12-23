import FWLoopEnd

/-! A single selector run after observing the submitted codes. Its
    request contains the page and the codes, never a list of tests.
    Reading a specified row needs no complexity-class assumption. -/
namespace FinalWeave.AfterSelect
open Complexity BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section

theorem demand_fp {P C R : Bits → Bits} (hp : P∈FP) (hc : C∈FP) (hr : R∈FP) :
    FPPred (fun x => demand (P x) (C x) (R x)) := by
  obtain ⟨_,contract⟩ := Shore.contract
  have test : FPPred (fun x => x∈Shore.body) := exists_decisionFn_of_mem_P contract.cheap
  exact test.comp (mem_FP_pair (mem_FP_pair hp hc) hr)

theorem reader :
    ∃ J∈FP, ∀ p c r : Bits, J (pair (pair p c) r)=[decide (demand p c r)] := by
  have pp := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have cc := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  refine ⟨_,(demand_fp pp cc pairSnd_mem_FP).flag_mem_FP,fun p c r => ?_⟩
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair]

def changeAt (p c d u r : Bits) :=
  r.length=Shore.width p ∧ demand p c r ∧ ¬demand p d r ∧ demand p u r

private def test : Language :=
  {z | let w := pairFst z
       let p := pairFst (pairFst (pairFst w))
       let c := pairSnd (pairFst (pairFst w))
       let d := pairSnd (pairFst w)
       let u := pairSnd w
       changeAt p c d u (pairSnd z)}

private theorem test_fp : test∈P := by
  have cd := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have pc := mem_FP_comp cd pairFst_mem_FP
  have p := mem_FP_comp pc pairFst_mem_FP
  have c := mem_FP_comp pc pairSnd_mem_FP
  have d := mem_FP_comp cd pairSnd_mem_FP
  have u := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have size := FPPred.eq UnaryFn.index ((uniformCompactRowLength_unary 2).comp p)
  exact (size.and ((demand_fp p c pairSnd_mem_FP).and
    ((demand_fp p d pairSnd_mem_FP).not.and (demand_fp p u pairSnd_mem_FP)))).mem_P

private theorem check (p c d u r : Bits) :
    pair (pair (pair (pair p c) d) u) r ∈ test ↔ changeAt p c d u r := by
  simp only [test,Set.mem_setOf_eq,pairFst_pair,pairSnd_pair]

theorem triple (eq : Complexity.P=Complexity.NP) :
    ∃ J∈FP, ∀ p c d u : Bits, (∃ r, changeAt p c d u r) →
      changeAt p c d u (J (pair (pair (pair p c) d) u)) := by
  obtain ⟨q,contract⟩ := Shore.contract
  obtain ⟨J,fast,ok⟩ := ReturnSearch.selector eq q test_fp
  refine ⟨J,fast,fun p c d u found => (check p c d u _).mp (ok _ ?_).2⟩
  obtain ⟨r,hit⟩ := found
  apply mem_polyExistsLang.mpr
  refine ⟨r,hit.1.trans_le ((contract.bound p).trans ?_),(check p c d u r).mpr hit⟩
  apply polynomial_eval_mono_nat
  simp only [pair_length]
  omega

theorem uniform (eq : Complexity.P=Complexity.NP) :
    ∃ J∈FP, ∀ p c d : Bits, ¬LoopMax.preserves p c d →
      let j := J (pair (pair p c) d)
      j.length=Shore.width p ∧ demand p c j ∧ ¬demand p d j := by
  obtain ⟨J,fast,ok⟩ := triple eq
  have addCopy := mem_FP_pair id_mem_FP (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  refine ⟨_,mem_FP_comp addCopy fast,fun p c d bad => ?_⟩
  unfold LoopMax.preserves at bad
  push Not at bad
  obtain ⟨r,len,yes,no⟩ := bad
  have result := ok p c d c ⟨r,len,yes,no,yes⟩
  simp only [Function.comp_apply,id_eq,pairFst_pair,pairSnd_pair]
  exact ⟨result.1,result.2.1,result.2.2.1⟩

end
end FinalWeave.AfterSelect
#print axioms FinalWeave.AfterSelect.demand_fp
#print axioms FinalWeave.AfterSelect.reader
#print axioms FinalWeave.AfterSelect.triple
#print axioms FinalWeave.AfterSelect.uniform
