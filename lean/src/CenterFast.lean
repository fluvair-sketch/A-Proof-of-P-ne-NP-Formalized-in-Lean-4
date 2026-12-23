import CenterDefs
import ClockRepair

/-! A legal future board is an existentially quantified outcome,
not an input to the shared gate. Its length is bounded by the address
already being queried, even when no bound in |m| was assumed. -/
namespace KnotRoundTrip.Next.Center
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (Public best)
open scoped Classical
noncomputable section
variable {R : Language}

def target (R : Language) : Language := {z | covers R (pairFst z) (pairSnd z)}
def matrix (R : Language) : Language :=
  {z | legal R (pairFst (pairFst z)) (pairSnd z) ∧ best (pairSnd z) (pairSnd (pairFst z))}

theorem bounded (R : Language) : target R=polyExistsLang Polynomial.X (matrix R) := by
  ext z
  simp only [target,covers,mem_polyExistsLang,matrix,Set.mem_ofPred_eq,pairFst_pair,
    pairSnd_pair,Polynomial.eval_X]
  refine ⟨fun ⟨w,h,p⟩ => ⟨w,?_,h,p⟩,fun ⟨w,_,h,p⟩ => ⟨w,h,p⟩⟩
  have r := pairSnd_length_le z
  have n := p.1.1
  unfold Shores.span at n;omega

theorem matrix_fast (p : R∈P) (h : BarrierRoundTrip.Boundary.peak∈P) :
    matrix R∈P := by
  have A : FPPred (fun z => z∈R) := exists_decisionFn_of_mem_P p
  have B : FPPred (fun z => z∈BarrierRoundTrip.Boundary.peak) := exists_decisionFn_of_mem_P h
  have i := mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP
  have j := mem_FP_pair pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  apply FPPred.mem_P
  exact ((A.comp i).and (B.comp j)).of_iff fun z => by
    simp only [matrix,legal,BarrierRoundTrip.Boundary.peak,Set.mem_ofPred_eq,pairFst_pair,
      pairSnd_pair,Function.comp_apply]

theorem uniform (r : R∈NP) (eq : P=NP) : Public (issued R) := by
  have e : coNP=P := (NP_eq_coNP_of_P_eq_NP eq).symm.trans eq.symm
  have a : R∈P := by rw [eq];exact r
  have c : BarrierRoundTrip.Boundary.peak∈P := by
    rw [←e];exact BarrierRoundTrip.Boundary.co_complete.1
  have u : target R∈P := by
    rw [eq,bounded];exact exists_bound _ (matrix_fast a c)
  have t : FPPred (fun z => z∈target R) := exists_decisionFn_of_mem_P u
  exact t.of_iff fun z => (decide_eq_true_iff (p:=covers R (pairFst z) (pairSnd z))).symm


end
end KnotRoundTrip.Next.Center
