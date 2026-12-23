import OwnGather
import OwnScatterForward
import OwnScatterBack
import OwnMacroPath

/-! Reuse exactly the simulation boundary witnesses from
Complexitylib's corr_macroStep_explicit. No bound depends on
the number M of old materialized blocks. -/
namespace CoastlineQ.Own.Macro
open Complexity Complexity.TM Complexity.NTM.SingleTape
open scoped Classical
noncomputable section
variable {k : ℕ} (N : NTM k)

theorem add (z : Physical N) (a b : ℕ) :
    faults N z (a+b)=faults N z a+faults N (atStep N z a) b := by
  have h := Motion.split (Predict.predictor N) z a b
  have e : Motion.frame (NTM.singleTapeSim N).toTM z a=atStep N z a :=
    MacroPath.frames (NTM.singleTapeSim N) z a
  rw [←MacroPath.changes,←MacroPath.changes,←MacroPath.changes,←e]
  exact h

private theorem idle (t : Tape) (h : ∀ j, 1≤j → t.cells j≠Γ.start) :
    (t.move (idleDir t.read)).read≠Γ.start := by
  by_cases s : t.read=Γ.start
  · rw [idleDir_right_of_start s]
    exact h _ (Nat.succ_pos _)
  rw [idleDir,ite_eq_right s]
  exact s

private theorem idle_write (t : Tape) (h : ∀ j, 1≤j → t.cells j≠Γ.start) :
    (t.writeAndMove (readBackWrite t.read).toΓ (idleDir t.read)).read≠Γ.start := by
  by_cases a : t.head=0
  · unfold Tape.writeAndMove
    rw [Tape.write,ite_eq_left a]
    exact idle t h
  rw [writeAndMove_readBack t (h _ (by omega))]
  exact idle t h

theorem split_three (z : Physical N) (a b : ℕ) :
    faults N z (a+b+b+1) ≤
      faults N z a + faults N (atStep N z a) b +
      faults N (atStep N (atStep N z a) b) b + 1 := by
  rw [add N z _ 1,add N z (a+b) b,add N z a b]
  have step : atStep N z (a+b)=atStep N (atStep N z a) b :=
    (NTM.singleTapeSim N).trace_add_fun a b (fun _ => false) z
  rw [step]
  exact Nat.add_le_add_left Macro.bound _

set_option maxHeartbeats 850000 in
theorem linear (hk : 1≤k) {M : ℕ} {z : Physical N} {c : Cfg k N.Q}
    (hc : Corr N M z c) (active : c.state≠N.qhalt) :
    faults N z (macroLen k M)≤15*k+6 := by
  let b := 3*k*(M+1)+1
  let a := 1+3*k*M+1+blockStart k (M+1)
  let r := N.δ false c.state c.input.read (fun j => (c.work j).read) c.output.read
  let action := fun i => (r.2.1 i,r.2.2.2.2.1 i)
  let o := (r.2.2.1,r.2.2.2.2.2)
  let Y := atStep N z a
  let Z := atStep N Y b
  obtain ⟨start,inv⟩ := run_to_scatter1 N hc active false
  have head : (Y.work 0).head=blockStart k 1 := by
    unfold Y a atStep;rw [start,blockStart_one]
  have work : SimInvAt k (Y.work 0) c.work M := by
    unfold Y a atStep;rw [start];exact inv
  have hi : Y.input.read≠Γ.start := by
    unfold Y a atStep;rw [start];exact idle _ hc.inputWf
  have ho : Y.output.read≠Γ.start := by
    unfold Y a atStep;rw [start];exact idle_write _ hc.outputWf
  have dir (i : Fin k) (s : (c.work i).head=0) : (action i).2=Dir3.right :=
    (N.δ_right_of_start false c.state c.input.read (fun j => (c.work j).read)
      c.output.read).2.1 i (by rw [Tape.read,s];exact hc.inv.wfStart i)
  have forward := ScatterForward.linear N c M r.1 action o r.2.2.2.1
    c.input.read c.output.read Y (by unfold Y a atStep;rw [start])
    head work hk dir hi ho
  obtain ⟨tape,state,correct,position⟩ := scatter1_sweep N false c M r.1 action o r.2.2.2.1
    c.input.read c.output.read Y (by unfold Y a atStep;rw [start];rfl)
    head work hk dir hc.wbeyond hi ho
  have back := ScatterBack.linear N c M hk r.1 o r.2.2.2.1 c.input.read c.output.read action Z
    (by unfold Z b atStep;rw [state]) (by unfold Z b atStep;rw [state];exact position)
    (by unfold Z b atStep;rw [state];exact correct) hc.inv.wfStart hc.inv.noStart hc.inv.heads_le
    (by unfold Z b atStep;rw [state];exact hi) (by unfold Z b atStep;rw [state];exact ho)
  apply (split_three N z a b).trans
  have first : faults N z a≤4*k+3 := Gather.sharp hk hc active
  change faults N Y b≤9*k+1 at forward
  change faults N Z b≤2*k+1 at back
  change faults N z a+faults N Y b+faults N Z b+1≤_
  omega

theorem price (hk : 1≤k) : MacroPath.Price N := by
  intro M z c corr live
  exact (linear N hk corr live).trans (by nlinarith)

end
end CoastlineQ.Own.Macro
#print axioms CoastlineQ.Own.Macro.linear
#print axioms CoastlineQ.Own.Macro.price
