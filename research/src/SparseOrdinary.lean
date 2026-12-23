import SparseFast
import OracleWindow
import Complexitylib.Classes.P.FinsetDomain
import Complexitylib.Classes.P.Verdict

/-! Eliminate any polynomial-time oracle, in particular any finite
oracle. The ordinary program simulates the complete finite code
over all inputs and is chosen independently of its input. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT 
open BarrierRoundTrip.OracleCompile (Job Code)
open scoped Classical
noncomputable section
open OracleControl (tick test from_det)
open BarrierRoundTrip.Relative (fast)

theorem same_tick {r k : ℕ} (C : Code r k) (A : BooleanOracle)
    (m : ℕ) (u : Config r k) :
    tick C A m u=true ↔ ((update C A)^[m] u).output.cells 1=Γ.one := by
  induction m generalizing u with
  | zero => exact decide_eq_true_iff
  | succ m ih =>
    rw [tick,Function.iterate_succ_apply]
    exact ih _

theorem observed {A : W → BooleanOracle} (h : permitted A)
    (j : Job) {p z : W → W} (u : p∈FP) (v : z∈FP) :
    FPPred (fun x => test j (A (p x)) (z x)=true) :=
  (last_cell j.code h u v (charged j v)).of_iff
    (fun x => (same_tick j.code (A (p x)) (duration j (z x))
      (OracleCfg.init j.code.start (z x))).symm)

def language (A : BooleanOracle) : Language := {x | A x=true}
def oracle (L : Language) : BooleanOracle := fun w => decide (w∈L)

theorem inactive {A : BooleanOracle} (p : language A∈P) :
    permitted (fun _ => A) := by
  have f : FPPred (fun z => A z=true) := exists_decisionFn_of_mem_P p
  exact f.comp pairSnd_mem_FP

theorem erased {A : BooleanOracle} {L : Language} (p : language A∈P) (q : fast A L) :
    L∈P := by
  obtain ⟨j,t⟩ := from_det A q
  have h := observed (inactive p) j (constFn_mem_FP []) id_mem_FP
  exact FPPred.mem_P (h.of_iff (q:=fun z => z∈L) t)

theorem finite (L : Language) (p : L.Finite) : language (oracle L)∈P := by
  let g := fun x : W => if x∈p.toFinset then [true] else []
  have u : g∈FP := ite_mem_finset_mem_FP (fun _ => [true]) p.toFinset
  have v := FPPred.getBit u (UnaryFn.const 0)
  apply FPPred.mem_P
  refine v.of_iff (q:=fun x => x∈language (oracle L)) (fun x => ?_)
  by_cases f : x∈L <;> simp [language,oracle,g,f]

theorem finite_erase {L S : Language} (h : S.Finite) (t : fast (oracle S) L) : L∈P :=
  erased (finite S h) t

end
end KnotRoundTrip.Next.Sparse
