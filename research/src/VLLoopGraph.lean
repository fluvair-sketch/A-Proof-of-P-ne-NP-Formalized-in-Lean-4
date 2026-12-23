import VLLoopHistories
import CoLevel

/-!
Checking the proposed common row is coNP-complete, even though a
single entry and its inverse switch are in FP. At the root the graph
recovers exactly the previous greatest-candidate language.
-/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Source (Word)

def graph : Language := {z | pairSnd z = perm (pairFst (pairFst z)) (pairSnd (pairFst z))}

theorem verify_all (z : Word) :
    z ∈ graph ↔ z ∈ polyForallLang Thread.radius (tableTest false) := by
  let x := pairFst (pairFst z)
  let a := pairSnd (pairFst z)
  let b := pairSnd z
  have per (w) : pair z w ∈ tableTest false ↔ localEq x a b w := by
    simp only [tableTest,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
    rfl
  have eq : z ∈ graph ↔ Match x a b := (unique false x a b).symm
  rw [eq,mem_polyForallLang]
  constructor
  · intro m w _
    apply (per w).mpr
    rcases m with ⟨u,v,h⟩|none
    · exact Or.inl ⟨u,v,h w⟩
    · exact Or.inr none
  · intro test
    apply (all_iff false x a b).mpr
    intro w len
    have cap := (pairFst_length_le (pairFst z)).trans (pairFst_length_le z)
    exact (per w).mp (test w (by
      rw [Thread.radius,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_X,Polynomial.eval_C]
      unfold Shores.span x at len
      omega))

theorem graph_at (x b : Word) :
    pair (pair x (root x)) b ∈ graph ↔ Thread.best x b := by
  simp only [graph,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · rintro rfl
    exact wrap x
  · intro best
    exact le_antisymm ((wrap x).2 _ best.1) (best.2 _ (wrap x).1)

theorem graph_complete : coNPComplete graph := by
  have up : graph ∈ coNP := by
    rw [Set.ext verify_all,← CoLevel.pi_one,PiP_one]
    exact ⟨_,_,table_fp false,rfl⟩
  apply Boundary.co_complete.transfer up
  have key := mem_FP_comp pairFst_mem_FP (Shores.repeated_fp false)
  refine ⟨_,mem_FP_pair (mem_FP_pair pairFst_mem_FP key) pairSnd_mem_FP,fun z => ?_⟩
  exact (graph_at (pairFst z) (pairSnd z)).symm

theorem graph_iff : graph ∈ P ↔ P = NP := by
  constructor
  · intro g
    have test : FPPred (fun z => z ∈ graph) := exists_decisionFn_of_mem_P g
    have r := Shores.repeated_fp false
    have both := mem_FP_pair (mem_FP_pair id_mem_FP r) r
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    apply (test.comp both).not.of_iff
    intro x
    change pair (pair x (root x)) (root x) ∉ graph ↔ _
    rw [graph_at]
    have h : Thread.best x (root x) ↔ x ∉ SAT.ThreeSAT.language :=
      ⟨fun b yes => Bool.false_ne_true ((Shores.repeated_side x false).symm.trans
        ((Thread.answer b).1.mpr yes)),fun no => Thread.zero_case no⟩
    exact (not_congr h).trans not_not
  · intro eq
    have h : coNP = P := (NP_eq_coNP_of_P_eq_NP eq).symm.trans eq.symm
    exact h ▸ graph_complete.1

theorem conclusion :
    NPComplete challenge ∧ simple ∈ P ∧ coNPComplete graph ∧
    (graph ∈ P ↔ Uniform) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ graph ∉ P) :=
  ⟨complete,P_simple,graph_complete,graph_iff.trans uniform_iff.symm,
    bridge.2.2.trans (not_congr (uniform_iff.trans graph_iff.symm))⟩

end
end VerifierLift.Loop
