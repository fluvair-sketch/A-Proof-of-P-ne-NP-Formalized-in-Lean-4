import FWBalance

/-! Test for a unique failed row of the prescribed width. Both searches
    explicitly check row lengths, including outside the packet domain. -/
namespace CoastlineQ.Own.Cube
open Complexity
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open Feedback.Native
open scoped Classical
noncomputable section

def Solo (p c : W) :=
  ∃ y : W, y.length=Shore.width p ∧
    ∀ z : W, z.length=Shore.width p → (¬demand p c z ↔ z=y)

private def miss : Language :=
  {z | (pairSnd z).length=Shore.width (pairFst (pairFst z)) ∧ z∉Shore.body}

/-- The first row is already present. Test a proposed *different* failed row. -/
private def other : Language :=
  {z | pair (pairFst (pairFst z)) (pairSnd z) ∈ miss ∧ pairSnd z ≠ pairSnd (pairFst z)}

private theorem miss_P : miss∈P := by
  obtain ⟨_,contract⟩ := Shore.contract
  have check : FPPred (fun z => z∈Shore.body) := exists_decisionFn_of_mem_P contract.cheap
  have len := (uniformCompactRowLength_unary 2).comp
    (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  exact ((FPPred.eq UnaryFn.index len).and check.not).mem_P

private theorem other_P : other∈P := by
  have check : FPPred (fun z => z∈miss) := exists_decisionFn_of_mem_P miss_P
  have candidate := mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP
  have same := nativeStepWordEq_FP pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  exact ((check.comp candidate).and same.not).mem_P

private theorem miss_iff (p c y : W) :
    pair (pair p c) y ∈ miss ↔ y.length=Shore.width p ∧ ¬demand p c y := by
  simp only [miss,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,demand]

private theorem other_iff (p c y z : W) :
    pair (pair (pair p c) y) z ∈ other ↔
      (z.length=Shore.width p ∧ ¬demand p c z) ∧ z≠y := by
  simp only [other,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,miss_iff]

private theorem solo_iff {q : Polynomial ℕ} (bound : ∀ p, Shore.width p≤q.eval p.length)
    (p c : W) :
    pair p c ∈ polyExistsLang q (miss ∩ (polyExistsLang q other)ᶜ) ↔ Solo p c := by
  have fit : Shore.width p ≤ q.eval (pair p c).length :=
    (bound p).trans (polynomial_eval_mono_nat q (by rw [pair_length];omega))
  simp only [mem_polyExistsLang,Set.mem_inter_iff,Set.mem_compl_iff,miss_iff,other_iff]
  constructor
  · rintro ⟨y,_,⟨len,bad⟩,unique⟩
    refine ⟨y,len,fun z hz => ⟨fun no => ?_,fun eq => eq.symm ▸ bad⟩⟩
    by_contra ne
    have room : z.length ≤ q.eval (pair (pair p c) y).length :=
      (hz.trans_le fit).trans (polynomial_eval_mono_nat q (by simp only [pair_length];omega))
    exact unique ⟨z,room,⟨hz,no⟩,ne⟩
  rintro ⟨y,len,unique⟩
  refine ⟨y,len.trans_le fit,⟨len,(unique y len).mpr rfl⟩,?_⟩
  rintro ⟨z,_,⟨hz,no⟩,ne⟩
  exact ne ((unique z hz).mp no)

theorem solo_fp (eq : P=NP) {U V : W → W} (hu : U∈FP) (hv : V∈FP) :
    FPPred (fun x => Solo (U x) (V x)) := by
  obtain ⟨q,contract⟩ := Shore.contract
  have more : polyExistsLang q other∈P := eq.symm ▸ exists_bound q other_P
  have one : polyExistsLang q (miss ∩ (polyExistsLang q other)ᶜ)∈P :=
    eq.symm ▸ exists_bound q (P_inter miss_P (P_compl more))
  have check : FPPred (fun z => z∈polyExistsLang q (miss ∩ (polyExistsLang q other)ᶜ)) :=
    exists_decisionFn_of_mem_P one
  exact (check.comp (mem_FP_pair hu hv)).of_iff (fun z => solo_iff contract.bound (U z) (V z))

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.solo_fp
