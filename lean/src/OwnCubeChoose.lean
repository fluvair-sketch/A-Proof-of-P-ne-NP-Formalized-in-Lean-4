import OwnCubeChooseSolo

/-! One program on the original list encoding. Prefer an agreeing code
    with one failed row whenever one exists, preserving general agreement. -/
namespace CoastlineQ.Own.Cube
open Complexity
open BarrierRoundTrip
open KnotRoundTrip.Next
open Feedback.Native
open scoped Classical
noncomputable section

def Prefers (A : W → W) :=
  ∀ p S, widthOK p S → (∃ c, agrees p c S ∧ Solo p c) →
    agrees p (Feedback.Native.print A p S) S ∧ Solo p (Feedback.Native.print A p S)

private def preferred : Language :=
  {z | z∈Feedback.Native.body ∧ Solo (pairFst (pairFst z)) (pairSnd z)}

private theorem preferred_P (eq : P=NP) : preferred∈P := by
  have test : FPPred (fun z => z∈Feedback.Native.body) :=
    exists_decisionFn_of_mem_P Feedback.Native.cheap
  exact (test.and (solo_fp eq (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP)).mem_P

private theorem preferred_iff {p c : W} {S : List W} (typed : widthOK p S) :
    pair (pack p S) c ∈ preferred ↔ agrees p c S ∧ Solo p c := by
  simp only [preferred,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,Feedback.Native.check typed]
  rw [pack,pairFst_pair]

theorem prefer (eq : Complexity.P=Complexity.NP) : ∃ A∈FP, chooses A ∧ Prefers A := by
  obtain ⟨G,fast,solve⟩ := ReturnSearch.selector eq (Polynomial.X^3) (preferred_P eq)
  obtain ⟨F,cheap,ordinary⟩ := Feedback.Native.uniform eq
  have test : FPPred (fun z => z∈preferred) := exists_decisionFn_of_mem_P (preferred_P eq)
  let A := fun x => if pair x (G x) ∈ preferred then G x else F x
  have program : A∈FP := (test.comp (mem_FP_pair id_mem_FP fast)).ite_mem_FP fast cheap
  refine ⟨A,program,?_,?_⟩
  · intro p S typed existsCode
    unfold Feedback.Native.print A
    split
    · next yes => exact ((preferred_iff typed).mp yes).1
    · exact ordinary p S typed existsCode
  intro p S typed available
  obtain ⟨c,works,one⟩ := available
  have input : pack p S ∈ polyExistsLang (Polynomial.X^3) preferred := by
    refine mem_polyExistsLang.mpr ⟨c,?_,(preferred_iff typed).mpr ⟨works,one⟩⟩
    rw [Polynomial.eval_pow,Polynomial.eval_X]
    exact works.1.trans (Nat.pow_le_pow_left
      (show p.length ≤ (pack p S).length by rw [pack,pair_length];omega) _)
  have yes := (solve _ input).2
  unfold Feedback.Native.print A
  rw [ite_eq_left yes]
  exact (preferred_iff typed).mp yes

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.prefer
