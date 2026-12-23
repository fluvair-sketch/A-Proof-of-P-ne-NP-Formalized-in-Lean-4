import ThirdCacheRun
import ThirdGate

/-! After the round trip the real input may be replaced by any
tape at all. The simulated decider uses only the previously stored
word as its virtual input. The whole physical prefix has linear cost. -/
namespace Elevator.Third.Cache
open Complexity
open scoped Classical
noncomputable section
variable {n : ℕ} (M : TM n)
def liftCfg (c : Cfg (n+1) (TM.retargetInput M).Q) : Cfg (n+1) (machine M).Q :=
  ⟨Sum.inr c.state,c.input,c.work,c.output⟩

theorem mimic {c d : Cfg (n+1) (TM.retargetInput M).Q}
    (s : (TM.retargetInput M).step c=some d) :
    (machine M).step (liftCfg M c)=some (liftCfg M d) := by
  have ne := TM.state_ne_qhalt_of_step s
  have ne' : (liftCfg M c).state ≠ (machine M).qhalt := fun h => ne (Sum.inr.inj h)
  rw [TM.step,ite_eq_right ne] at s
  rw [TM.step,ite_eq_right ne',←Option.some.inj s];rfl

theorem follows {c d : Cfg (n+1) (TM.retargetInput M).Q} {t : ℕ}
    (path : (TM.retargetInput M).reachesIn t c d) :
    (machine M).reachesIn t (liftCfg M c) (liftCfg M d) := by
  induction path with
  | zero => exact .zero
  | step s _ ih => exact .step (mimic M s) ih

def restart (x : Bits) (external : Tape) :=
  liftCfg M (TM.retargetInitCfg M x external)
theorem handoff (x : Bits) :
    (machine M).reachesIn (2*x.length+4) ((machine M).initCfg x)
      (restart M x (Walk.board x 0)) := ready M x

variable {L : Language} {T : ℕ → ℕ}
theorem independent (ok : M.DecidesInTime L T) (x : Bits) (external : Tape) :
    ∃ d t, t≤T x.length ∧ (machine M).reachesIn t (restart M x external) d ∧
       (machine M).halted d ∧ (x∈L → d.output.cells 1=Γ.one) ∧
       (x∉L → d.output.cells 1=Γ.zero) := by
  obtain ⟨c,t,le,run,h,a,b⟩ := TM.retargetInput_reachesIn_halted_of_decidesInTime M ok x external
  refine ⟨_,t,le,follows M run,?_,a,b⟩
  exact congrArg Sum.inr h

theorem preserves (ok : M.DecidesInTime L T) :
    (machine M).DecidesInTime L (fun l => 2*l+4+T l) := by
  intro x
  obtain ⟨c,t,l,run,h,a,b⟩ := independent M ok x (Walk.board x 0)
  exact ⟨_,_,Nat.add_le_add_left l _,(machine M).reachesIn_trans (handoff M x) run,h,a,b⟩

theorem first (x : Bits) {p : ℕ} (le : p≤x.length) :
    arrival (machine M) x p p ∧ read (machine M) x p=tape x p ∧
    ((run (machine M) x (p+1)).work (Fin.last n)).cells p=tape x p ∧
    ((run (machine M) x (2*x.length+4)).work (Fin.last n)).cells p=tape x p := by
  have e := le.trans (Nat.le_succ _)
  exact ⟨⟨(position M x e).1,fun i lt => ((position M x (lt.le.trans e)).1).trans_lt lt⟩,
    (position M x e).2.1,paid M x (Nat.lt_succ_self _) (Nat.succ_le_succ le),retained M x p⟩

theorem decisive {f : SAT.CNF} (sat : f.Satisfiable) :
    let x := Tail.base f
    let m := Tail.cut f
    (∀ t, Depth.net Tail.regular Circuit.closed x (machine M) t ↔ t<m) ∧
    read (machine M) x m=Γ.one ∧ read (machine M) (Tail.other f) m=Γ.zero ∧
    ((run (machine M) x (m+1)).work (Fin.last n)).cells m=Γ.one ∧
    ((run (machine M) (Tail.other f) (m+1)).work (Fin.last n)).cells m=Γ.zero ∧
    ((run (machine M) x (2*x.length+4)).work (Fin.last n)).cells m=Γ.one ∧
    ((run (machine M) (Tail.other f) (2*x.length+4)).work (Fin.last n)).cells m=Γ.zero := by
  intro x m
  obtain ⟨l,e,_,u,v⟩ := Tail.bounds f
  have a : m≤x.length := by unfold m x;omega
  obtain ⟨ar,h,i,k⟩ := first M x a
  obtain ⟨_,g,j,w⟩ := first M (Tail.other f) (a.trans_eq e.symm)
  rw [e] at w
  exact ⟨Tail.lifespan sat ar,h.trans u,g.trans v,i.trans u,j.trans v,k.trans u,w.trans v⟩

end
end Elevator.Third.Cache
#print axioms Elevator.Third.Cache.independent
#print axioms Elevator.Third.Cache.preserves
#print axioms Elevator.Third.Cache.decisive
