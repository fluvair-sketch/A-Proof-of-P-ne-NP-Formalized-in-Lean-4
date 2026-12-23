import MiddleInformation
import Complexitylib.SAT.ThreeSAT.Completeness

/-!
Both reverse maps consume the same public P-board, and nothing
from the original source. The first compression is polynomial-time
exactly under the equality hypothesis. The return maps and truth
preservation are unconditional.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

def leftBoard (z : W) := (left (state z)).encode
def rightBoard (z : W) := (expand z).encode

theorem left_fast : leftBoard∈FP := by
  have nilF : (fun _ : W => CNF.encode [])∈FP := constFn_mem_FP _
  have h := write_guards id_mem_FP (UnaryFn.const 0) nilF
  apply mem_FP_of_eq h
  intro z
  have eq (m : State) : guards m 0=left m := by
    rcases m with ⟨a,b⟩;cases a <;> cases b <;> rfl
  simp only [id_eq,List.append_nil,eq,leftBoard]

theorem right_fast : rightBoard∈FP := generate

theorem source_complete : NPComplete source := complete_of ThreeSAT.NPHard_language
theorem exact_cost : compress∈FP ↔ P=NP := compression_iff ThreeSAT.NPHard_language

/-- A public reusable encoding may carry auxiliary material. The
two queries alone suffice to recover both availability flags from
that encoding; no call back to the old formula is required. -/
theorem reusable :
    (∃ C∈FP, publiclySolves C) ↔ P=NP := by
  constructor
  · rintro ⟨C,f,p⟩
    obtain ⟨r,g,s⟩ := recover p
    have u := mem_FP_comp (mem_FP_comp pairFst_mem_FP f) g
    apply exact_cost.mp
    apply mem_FP_of_eq (mem_FP_pair u pairSnd_mem_FP)
    intro z
    simp only [Function.comp_apply,s,compress,board]
  · intro eq
    let C := fun q => pairFst (compress (pair q []))
    have fp : C∈FP := by
      have h := mem_FP_comp (mem_FP_pair id_mem_FP (constFn_mem_FP [])) (compress_fp eq)
      exact mem_FP_comp h pairFst_mem_FP
    refine ⟨C,fp,(public_iff).mpr ⟨id,id_mem_FP,fun q => ?_⟩⟩
    simp only [id_eq,C,no_reread,board,pairFst_pair]

theorem compression_result :
    NPComplete source ∧ language∈P ∧ (compress∈FP ↔ P=NP) ∧
    leftBoard∈FP ∧ rightBoard∈FP ∧
    ∀ z : W, let m := compress z
             pairSnd m=pairSnd z ∧
             (∀ b : Bool, PNP.PrefixLanguage.Live (leftBoard m) [b] ↔ branch (pairFst z) b) ∧
             (z∈source ↔ m∈language) ∧ (m∈language ↔ rightBoard m∈ThreeSAT.language) := by
  refine ⟨source_complete,in_P,exact_cost,left_fast,right_fast,fun z => ?_⟩
  intro m
  refine ⟨(same_question z).1,fun b => ?_,(same_question z).2⟩
  unfold m leftBoard compress
  rw [board_state,left_bit,on_branch]

theorem advance {D : Language} (p : D∈P) :
    {z | rightBoard z∈D}∈P := by
  have e : FPPred (fun z => z∈D) := exists_decisionFn_of_mem_P p
  exact FPPred.mem_P (e.comp right_fast)

end
end Elevator.Middle
#print axioms Elevator.Middle.source_complete
#print axioms Elevator.Middle.exact_cost
#print axioms Elevator.Middle.reusable
#print axioms Elevator.Middle.compression_result
#print axioms Elevator.Middle.advance
