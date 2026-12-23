import FWSourceStop
import OwnCubePressClock

/-! Compare the last physical transition in the retained board with the
    halt of the checkpoint machine. Keep the board and archive unchanged. -/
namespace FinalWeave.StopClock
open Complexity Complexity.TM
open KnotRoundTrip.Next
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
noncomputable section
variable {E j l H : ℕ} {m : Cube.Machines} {q : Process m} {A : TM j}
    {B : Port.Board E} (r : Record q A l B)
    {z : Cfg 1 (machine A).toTM.Q}

theorem split (path : (machine A).toTM.reachesIn H (Select.packet A l).cfg z)
    (halt : (machine A).toTM.halted z) :
    r.clock r.last+1≤H ∧
    (Press.opened r H=∅ ↔ r.clock r.last+1<H) ∧
    (Press.opened r H={r.last} ↔ r.clock r.last+1=H) := by
  obtain ⟨_,_,old,edge,_⟩ := r.step r.last
  have bound := (machine A).toTM.reachesIn_le_halt
    ((machine A).toTM.reachesIn_snoc old edge) path halt
  have empty (late : r.clock r.last+1<H) : Press.opened r H=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i h
    have l := (Press.time_iff r H i).mp h
    have p : r.clock i≤r.clock r.last :=
      if e : i=r.last then e ▸ le_rfl else (r.latest i e).le
    omega
  refine ⟨bound,⟨fun e => ?_,empty⟩,⟨fun e => ?_,fun e => ?_⟩⟩
  · by_contra! t
    have mem := (Press.time_iff r H r.last).mpr t
    rw [e] at mem
    exact Finset.notMem_empty _ mem
  · have mem : r.last ∈ Press.opened r H := e.symm ▸ Finset.mem_singleton_self _
    exact le_antisymm bound ((Press.time_iff r H r.last).mp mem)
  · rw [←e]
    exact (Press.times r).2.1

theorem actual (real : Shore.real A l) :
    ∃ H z, (machine A).toTM.reachesIn H (Select.packet A l).cfg z ∧
      (machine A).toTM.halted z ∧ z.output.cells 1≠Γ.one ∧
      64*H≤(Select.packet A l).d ∧ r.clock r.last+1≤H ∧
      (Press.opened r H=∅ ↔ r.clock r.last+1<H) ∧
      (Press.opened r H={r.last} ↔ r.clock r.last+1=H) := by
  obtain ⟨t,c,path,halt,no,limit,_⟩ := r.terminal real
  exact ⟨t,c,path,halt,no,limit,split r path halt⟩

theorem last_successor (path : (machine A).toTM.reachesIn H (Select.packet A l).cfg z)
    (halt : (machine A).toTM.halted z)
    {v w : Cfg 1 (machine A).toTM.Q}
    (old : (machine A).toTM.reachesIn (r.clock r.last) (Select.packet A l).cfg v)
    (edge : (machine A).toTM.step v=some w) :
    Press.opened r H={r.last} ↔ (machine A).toTM.halted w := by
  have post := (machine A).toTM.reachesIn_snoc old edge
  obtain ⟨bound,_,single⟩ := split r path halt
  rw [single]
  exact ⟨fun e => by rw [e] at post; exact (TM.reachesIn_right_unique path post) ▸ halt,
    fun stop => le_antisymm bound ((machine A).toTM.reachesIn_le_halt path post stop)⟩

/-- A recorded return to a real source-prefix boundary still has a
    nonhalting checkpoint strictly after its selected transition. The
    return-band membership is separate from the abstract Record fields. -/
theorem rewind {x : Qualified A} (r : Record q A x.val B)
    (path : (machine A).toTM.reachesIn H (Select.packet A x.val).cfg z)
    (halt : (machine A).toTM.halted z) {t : ℕ} {cf : Cfg j A.Q}
    (run : A.reachesIn t (A.initCfg ((family A).packet x)) cf) (pos : 0<t)
    (mem : r.clock r.last ∈ Slice.returnTimes A x t) :
    r.clock r.last+1<H ∧ Press.opened r H=∅ := by
  have early := (Slice.return_mem A x run mem).1
  obtain ⟨_,_,u,reach,live,_⟩ := Slice.exact_prefix A x run pos
  have bound := (machine A).toTM.reachesIn_le_halt reach path halt
  have strict : Slice.stopAt A x t<H := by
    apply lt_of_le_of_ne bound
    intro eq
    subst H
    exact live ((TM.reachesIn_right_unique path reach) ▸ halt)
  have final : r.clock r.last+1<H := lt_of_le_of_lt early strict
  exact ⟨final,(split r path halt).2.1.mpr final⟩

end
end FinalWeave.StopClock
#print axioms FinalWeave.StopClock.split
#print axioms FinalWeave.StopClock.actual
#print axioms FinalWeave.StopClock.last_successor
#print axioms FinalWeave.StopClock.rewind
