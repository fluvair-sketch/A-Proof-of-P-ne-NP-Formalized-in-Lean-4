import ExpoRate
import ExpoDensity
import SparseOrdinary
import Complexitylib.Classes.NP.Reduction

/-! Mathematical padding versus a polynomial-time transducer.
The public word contains a complete argument and an explicit
unary budget. Reading the budgeted computation is in ordinary P,
even though at the exponential padding it agrees with the hard
language on every argument. -/
namespace KnotRoundTrip.Next.Expo
open Complexity
open Complexity.TM (regCells regTape regCells_one regCells_blank)
open Tally (Act safe apply preserve)
open scoped Classical
noncomputable section
open BarrierRoundTrip.OracleCompile (encode renameCfg)
open OracleControl (tick)

def blankOracle := Sparse.oracle (∅ : Language)
def code := encode evaluator.toOracleTM (Fintype.equivFin evaluator.toOracleTM.Q)
def run (z : W) := tick code blankOracle (pairSnd z).length (OracleCfg.init code.start (pairFst z))
def question : Language := {z | run z=true}

theorem fast : question∈P := by
  have empty : Sparse.language blankOracle∈P := Sparse.finite _ Set.finite_empty
  have h := Sparse.last_cell code (Sparse.inactive empty)
    (constFn_mem_FP []) pairFst_mem_FP UnaryFn.index
  exact FPPred.mem_P (h.of_iff (q:=fun z => z∈question)
    (fun z => (Sparse.same_tick code blankOracle (pairSnd z).length
      (OracleCfg.init code.start (pairFst z))).symm))

theorem real {x b : W} (t : duration x.length≤b.length) :
    pair x b∈question ↔ x∈hard := by
  let e := Fintype.equivFin evaluator.toOracleTM.Q
  have h := (TM.toOracleTM_decidesInTime_iff evaluator blankOracle hard duration).mpr correct
  obtain ⟨y,s,v,q,k,a,r⟩ := h x
  have j := OracleControl.emulated blankOracle e q k (v.trans t)
  change run (pair x b)=true ↔ _
  rw [run,pairSnd_pair,pairFst_pair]
  change tick (encode evaluator.toOracleTM e) blankOracle b.length
    (renameCfg e (evaluator.toOracleTM.initCfg x))=true ↔ _
  rw [j,decide_eq_true_eq]
  refine ⟨fun p => ?_,a⟩
  by_contra u
  rw [r u] at p;contradiction

def pad (x : W) := pair x (List.replicate (791*((x.length+1)^2*(2^x.length+1))) false)
theorem exact_pad (x : W) : pad x∈question ↔ x∈hard :=
  real (by rw [List.length_replicate];exact upper _)

theorem no_fp : ¬∃ f∈FP, ∀ x, f x∈question ↔ x∈hard := by
  rintro ⟨f,p,h⟩
  have e : f ⁻¹' question=hard := Set.ext h
  exact slow (e ▸ mem_P_preimage p fast)

theorem obstruction :
    question∈P ∧ hard∈EXP ∧ hard∉DTIME third ∧ hard∉P ∧
    (∀ x, pad x∈question ↔ x∈hard) ∧ pad∉FP ∧
    (∀ S∈NP, hard ≤ₚ S → P≠NP) := by
  refine ⟨fast,exponential,lower,slow,exact_pad,fun p => no_fp ⟨_,p,exact_pad⟩,?_⟩
  intro S p t u
  obtain ⟨f,h,v⟩ := t
  have e : hard=f ⁻¹' S := Set.ext v
  exact slow (e.symm ▸ mem_P_preimage h (show S∈P by rw [u];exact p))

end
end KnotRoundTrip.Next.Expo
