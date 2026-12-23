import HistoryWord
import SparseOrdinary

/-! Read all actual output-cell changes in order, including when
the final answer is preceded by many transient edits. The extension
of a halted run is stationary and contributes no more letters. -/
namespace KnotRoundTrip.Next.History
open Complexity
open scoped Classical
noncomputable section
open BarrierRoundTrip.OracleCompile (Code encode renameCfg)
open B2 (Diagram)

def events (u : ℕ → Bool) (n : ℕ) : Diagram :=
  (List.range n).flatMap (fun j => change (u j) (u (j+1)))
theorem one_more (u : ℕ → Bool) (n : ℕ) :
    events u (n+1)=change (u 0) (u 1)++events (fun i => u (i+1)) n := by
  rw [events,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,events]
theorem quiet (b : Bool) (n : ℕ) : events (fun _ => b) n=[] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [one_more,ih];simp [change]

variable {r : ℕ} (M : TM r)
def dry : BooleanOracle := Sparse.oracle ∅
def states (M : TM r) := Fintype.equivFin M.toOracleTM.Q
def book := encode M.toOracleTM (states M)
abbrev Config (M : TM r) := OracleCfg r M.toOracleTM.Q
def readStep (x : Config M) (n : ℕ) :=
  decide (((Sparse.update (book M) dry)^[n] (renameCfg (states M) x)).output.cells 1=Γ.one)
def rewind (x : W) (n : ℕ) := events (readStep M (M.toOracleTM.initCfg x)) n

theorem started (x : Config M) : readStep M x 0=bit x.erase := rfl

theorem shift {x y : Config M} (h : M.toOracleTM.step dry x=some y) (i : ℕ) :
    readStep M x (i+1)=readStep M y i := by
  have e : Sparse.update (book M) dry (renameCfg (states M) x)=renameCfg (states M) y :=
    BarrierRoundTrip.OracleCompile.step_code (states M) h
  rw [readStep,readStep,Function.iterate_succ_apply,e]

theorem at_end {x : Config M} (h : M.toOracleTM.halted x) (n : ℕ) :
    events (readStep M x) n=[] := by
  have e : Sparse.update (book M) dry (renameCfg (states M) x)=renameCfg (states M) x :=
    BarrierRoundTrip.OracleCompile.halt_code (states M) h _
  have c : readStep M x=(fun _ => bit x.erase) := by
    funext i
    rw [readStep,Function.iterate_fixed e];rfl
  rw [c];exact quiet _ _

theorem track {x y : Config M} {k t : ℕ} (h : M.toOracleTM.reachesIn dry k x y)
    (v : M.toOracleTM.halted y) (b : k≤t) :
    Trace M k x.erase y.erase (events (readStep M x) t) := by
  induction h generalizing t with
  | zero => rw [at_end M v];exact .stop _
  | @step x a y k mv _ ih =>
    cases t
    · omega
    next t =>
      have z := M.erase_toOracleTM_step dry x
      rw [mv] at z
      have u : M.step x.erase=some a.erase := z.symm
      have e : (fun i => readStep M x (i+1))=readStep M a := funext (shift M mv)
      rw [one_more,e,shift M mv 0,started,started]
      exact .tick u (ih v (by omega))

theorem recorded {x : W} {y : Cfg r M.Q} {k t : ℕ} (h : M.reachesIn k (M.initCfg x) y)
    (v : M.halted y) (b : k≤t) : Trace M k (M.initCfg x) y (rewind M x t) := by
  obtain ⟨z,u,e⟩ := M.exists_toOracleTM_reachesIn_of_reachesIn_erase dry
    (M.toOracleTM.initCfg x) h
  subst y
  exact track M u v b

end
end KnotRoundTrip.Next.History
