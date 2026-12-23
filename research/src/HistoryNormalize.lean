import HistoryBill
import Complexitylib.Models.TuringMachine.UTM.Encoding

/-! Correctness requires termination and the right output on every
public word. No prior clock, space bound or computable enumeration of
correct machines is part of the hypothesis. -/
namespace Elevator.History
open Complexity Finset KnotRoundTrip.Next
open scoped Classical
noncomputable section
variable {n t : ℕ} {M : TM n} {x : List Bool} {L : Language}

def Correct (M : TM n) (L : Language) := ∀ x, ∃ c, M.reaches (M.initCfg x) c ∧
  M.halted c ∧ (x∈L → c.output.cells 1=Γ.one) ∧ (x∉L → c.output.cells 1=Γ.zero)

theorem counted {a b : Cfg n M.Q} (r : M.reaches a b) :
    ∃ j, M.reachesIn j a b := by
  induction r with
  | refl => exact ⟨0,.zero⟩
  | tail _ h ih =>
    obtain ⟨j,e⟩ := ih
    exact ⟨_,TM.reachesIn_snoc e h⟩

theorem clock (dec : Correct M L) : ∃ T, M.DecidesInTime L T := by
  choose c reach halt yes no using dec
  choose time ar using fun x => counted (reach x)
  let T := fun n => ∑ f : Fin n → Bool, time (List.ofFn f)
  refine ⟨T,fun x => ⟨_,time x,?_,ar x,halt x,yes x,no x⟩⟩
  have h := single_le_sum (s:=univ) (f:=fun f : Fin x.length → Bool => time (List.ofFn f))
    (fun _ _ => Nat.zero_le _) (mem_univ x.get)
  rwa [List.ofFn_get] at h

theorem correct_of_time {T : ℕ → ℕ} (run : M.DecidesInTime L T) : Correct M L := by
  intro x
  obtain ⟨c,_,_,r,h⟩ := run x
  exact ⟨c,TM.reaches_of_reachesIn r,h⟩

theorem unique_cfg {a b c : Cfg n M.Q} (r : M.reachesIn t a b)
    (p : M.reachesIn t a c) : b=c := by
  induction r with
  | zero => exact TM.reachesIn_zero_iff.mp p
  | step step _ ih =>
    cases p with
    | step z rest =>
      rw [Option.some_inj.mp (z.symm.trans step)] at rest
      exact ih rest

theorem unchanged_time (e : Horizontal.stopped M x t) :
    Horizontal.stopped M.normalize x t := by
  obtain ⟨c,r,h⟩ := e
  exact ⟨M.normalizeCfg c,by rw [←M.normalize_initCfg];exact M.normalize_reachesIn r,
    (M.normalize_halted _).mpr h⟩

theorem unchanged_space {s : ℕ → ℕ} (stop : Horizontal.stopped M x t)
    (a : Profile M x t s) : Profile M.normalize x t s := by
  rintro j lt d q
  obtain ⟨c,r,_⟩ := stop
  obtain ⟨w,p⟩ := earlier_cfg r (Nat.succ_le_of_lt lt)
  rw [←M.normalize_initCfg] at q
  have eq := unique_cfg q (M.normalize_reachesIn p)
  rw [eq]
  exact a j lt w p

theorem unchanged_constant (M : TM n) : Multiple.constant M.normalize=Multiple.constant M := by
  have e : M.Q ≃ M.normalize.Q := M.stateEquiv
  exact congrArg (fun m => m+6*(n+1)) (Fintype.card_congr e).symm

end
end Elevator.History
#print axioms Elevator.History.clock
#print axioms Elevator.History.unchanged_space
