import ThirdNet
import Complexitylib.Models.TuringMachine.Subroutines.CopyOutput

/-! A single permitted linear-time operation eliminates all
same-length raw input rivals by reading the input in full. This
says nothing about the running time of evaluating its truth. -/
namespace Elevator.Third.Scan
open Complexity
noncomputable section
variable {n t : ℕ} {x y : Bits} {M : TM n}

theorem output {d : Tape} (a : d.HasOutput x) (b : d.HasOutput y)
    (len : y.length=x.length) : x=y := by
  apply List.ext_getElem len.symm
  intro i p q
  have e := (a.1 i p).symm.trans (b.1 i q)
  cases l : x[i] <;> cases r : y[i] <;> first | rfl | (rw [l,r] at e;contradiction)

theorem same_end (p : M.halted (run M x t)) {s : ℕ}
    (q : M.halted (run M x s)) : run M x t = run M x s := by
  exact (after M x (le_max_left t s) p).symm.trans (after M x (le_max_right t s) q)

def written (M : TM n) (x : Bits) (t : ℕ) :=
  M.halted (run M x t) ∧ (run M x t).output.HasOutput x

theorem written_in {T : ℕ → ℕ} (p : M.ComputesInTime id T) (x : Bits) :
    ∃ t≤T x.length, written M x t ∧ M.reachesIn t (M.initCfg x) (run M x t) := by
  obtain ⟨c,t,lt,q,h,r⟩ := p x
  have same : run M x t=c := sim M q
  refine ⟨_,lt,?_⟩
  rw [written,same]
  exact ⟨⟨h,r⟩,q⟩

theorem exposes {T : ℕ → ℕ} (p : M.ComputesInTime id T)
    (a : written M x t) (len : y.length=x.length) (e : samePast M x y t) : x=y := by
  have same := local_eq M e
  have state : (run M x t).state=(run M y t).state := congrArg Prod.fst same
  have finish : M.halted (run M y t) := state.symm.trans a.1
  obtain ⟨s,_,⟨halt,out⟩,_⟩ := written_in p y
  have eq : (run M x t).output=(run M y t).output := congrArg (fun q => q.2.2.2) same
  rw [←same_end finish halt,←eq] at out
  exact output a.2 out len

theorem linear :
    ∃ M : TM 0, M.ComputesInTime id (fun n => n+2) ∧
      ∀ x : Bits, ∃ t≤x.length+2, written M x t ∧
        M.reachesIn t (M.initCfg x) (run M x t) ∧
        ∀ y : Bits, y.length=x.length → samePast M x y t → x=y := by
  let M : TM 0 := TM.copyInputToOutputTM
  have p : M.ComputesInTime id (fun n => n+2) := TM.copyInputToOutputTM_computesInTime 0
  refine ⟨M,p,fun x => ?_⟩
  obtain ⟨t,l,w,h⟩ := written_in p x
  exact ⟨t,l,w,h,fun _ len e => exposes p w len e⟩

end
end Elevator.Third.Scan
#print axioms Elevator.Third.Scan.linear
