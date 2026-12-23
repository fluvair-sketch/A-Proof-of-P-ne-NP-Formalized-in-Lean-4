import OwnPortFillData
import Complexitylib.Classes.P.BoundedQuant
import Complexitylib.Classes.P.Range

/-! The completion rule searches only the supplied formula and partial assignment.
    Pair projections are total, so no promise on the input is needed. -/
namespace CoastlineQ.Own.Port.Fill
open Complexity Complexity.SAT
open Needle (Bits)
open scoped Classical
noncomputable section

variable {Z U : Bits → Bits} {I J K : Bits → ℕ}

private theorem literal_fp (sign : Bool) (hi : UnaryFn I) :
    (fun x => [sign,sign] ++ List.replicate (2*I x) true ++ [false,true]) ∈ FP :=
  Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [sign,sign])
    ((UnaryFn.const 2).mul hi).mem_FP) (constFn_mem_FP [false,true])

theorem encoded_fp (hi : UnaryFn I) (hj : UnaryFn J) :
    (fun x => encoded (I x) (J x)) ∈ FP := by
  simp only [encoded,pin,CNF.encode_cons,CNF.encode_nil,Clause.encode_cons',Clause.encode_nil,
    List.append_nil]
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (literal_fp true hi)
    (Cobham.appendFn_mem_FP (literal_fp false hj) (literal_fp false hj)))
    (constFn_mem_FP [true,false])

private theorem equal_fp (hz : Z ∈ FP) (hu : U ∈ FP) :
    FPPred (fun x => Z x = U x) := by
  have bound : ∀ x, (Cobham.eqFlag (Z x) (U x)).length ≤ 1 := by
    intro x
    rcases Cobham.eqFlag_flag (Z x) (U x) with h|h <;> simp [h]
  exact (FPPred.of_bounded_key (eqFlagFn_mem_FP hz hu) bound (fun y => y=[true])).of_iff
    (fun x => Cobham.eqFlag_eq_true_iff (Z x) (U x))

private theorem split_fp (hz : Z ∈ FP) (hi : UnaryFn I) (hj : UnaryFn J) (hk : UnaryFn K) :
    FPPred (fun x => (Z x).take (K x) ∈ ThreeSAT.Syntax.language ∧
      ((Z x).drop (K x)).take (encoded (I x) (J x)).length = encoded (I x) (J x) ∧
      ((Z x).drop (K x)).drop (encoded (I x) (J x)).length ∈ ThreeSAT.Syntax.language) := by
  have valid : FPPred (fun x => x ∈ ThreeSAT.Syntax.language) :=
    exists_decisionFn_of_mem_P ThreeSAT.Syntax.language_mem_P
  have token := encoded_fp hi hj
  have width := UnaryFn.length token
  have tail := drop_mem_FP hz hk
  exact (valid.comp (take_mem_FP hz hk)).and
    ((equal_fp (take_mem_FP tail width) token).and (valid.comp (drop_mem_FP tail width)))

theorem occurs_fp (hz : Z ∈ FP) (hi : UnaryFn I) (hj : UnaryFn J) :
    FPPred (fun x => occurs (Z x) (I x) (J x)) := by
  have check := split_fp (mem_FP_comp pairFst_mem_FP hz) hi.lift hj.lift UnaryFn.index
  have search := FPPred.exists_lt ((UnaryFn.length hz).add (UnaryFn.const 1)) check
  simpa only [occurs,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
    using search

theorem blocked_fp (hz : Z ∈ FP) (hu : U ∈ FP) (hj : UnaryFn J) :
    FPPred (fun x => blocked (Z x) (U x) (J x)) := by
  have low : FPPred (fun w => (U (pairFst w))[(pairSnd w).length]?.getD false = false) :=
    (FPPred.getBit (mem_FP_comp pairFst_mem_FP hu) UnaryFn.index).not.of_iff
      (fun _ => by simp)
  have hit := occurs_fp (mem_FP_comp pairFst_mem_FP hz) UnaryFn.index hj.lift
  have search := FPPred.exists_lt (UnaryFn.length hu) (low.and hit)
  simpa only [blocked,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
    using search

theorem fill_fp (hz : Z ∈ FP) (hu : U ∈ FP) : (fun x => fill (Z x) (U x)) ∈ FP := by
  have n := ((UnaryFn.length hz).add (UnaryFn.const 1)).sub (UnaryFn.length hu)
  have flag := (blocked_fp (mem_FP_comp pairFst_mem_FP hz) (mem_FP_comp pairFst_mem_FP hu)
    ((UnaryFn.length hu).lift.add UnaryFn.index)).not.flag_mem_FP
  have out := Cobham.appendFn_mem_FP hu (flatMap_range_mem_FP flag n.mem_FP)
  simpa only [fill,List.map_eq_flatMap,Function.comp_apply,pairFst_pair,pairSnd_pair,
    List.length_replicate] using out

theorem complete_fp : complete ∈ FP := fill_fp pairFst_mem_FP pairSnd_mem_FP

theorem decision_fp : FPPred decision := by
  have check : FPPred (fun x => x ∈ pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  exact (check.comp (mem_FP_pair pairFst_mem_FP complete_fp)).of_iff
    (fun x => mem_pairLang_pair ThreeSAT.Witness (pairFst x) (complete x))

end
end CoastlineQ.Own.Port.Fill
#print axioms CoastlineQ.Own.Port.Fill.complete_fp
#print axioms CoastlineQ.Own.Port.Fill.decision_fp
