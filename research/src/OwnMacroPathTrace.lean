import OwnMacro
import OwnMotionTrace

/-! Constant-false traces are traces of the actual deterministic
transition table. The trace operation can freeze on halt, but a
correspondence boundary has a RUN state. Thus each completed macro
occupies exactly the claimed number of physical steps. -/
namespace CoastlineQ.Own.MacroPath
open Complexity Complexity.TM Complexity.NTM.SingleTape
open KnotRoundTrip.Next.Coast.Native (metaAtMost viewMeta)
open Macro
open scoped Classical
noncomputable section

variable {k M B R n m : ℕ} {N : NTM k} {c d : Cfg k N.Q} {z y : Physical N}

theorem false_step (N : NTM k) {c : Cfg k N.Q} (live : c.state ≠ N.qhalt) :
    N.toTM.step c = some (N.trace 1 (fun _ => false) c) := by
  simp [TM.step, NTM.toTM, NTM.trace, live]

theorem exact_trace (N : NTM k) (n : ℕ) (c : Cfg k N.Q)
    (live : (N.trace n (fun _ => false) c).state ≠ N.qhalt) :
    N.toTM.reachesIn n c (N.trace n (fun _ => false) c) := by
  induction n generalizing c with
  | zero => exact .zero
  | succ n ih =>
    have start : c.state ≠ N.qhalt := by
      intro stop
      rw [N.trace_halted _ _ stop] at live
      exact live stop
    have split : N.trace (n+1) (fun _ => false) c =
        N.trace n (fun _ => false) (N.trace 1 (fun _ => false) c) := by
      rw [Nat.add_comm n 1]
      exact N.trace_add_fun 1 n (fun _ => false) c
    rw [split] at live ⊢
    exact .step (false_step N start) (ih _ live)

theorem frames (L : NTM 1) (z : Cfg 1 L.Q) (n : ℕ) :
    Motion.frame L.toTM z n = L.trace n (fun _ => false) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tick (a : Cfg 1 L.Q) : Elevator.Third.tick L.toTM a = L.trace 1 (fun _ => false) a := by
      by_cases live : a.state = L.qhalt <;>
        simp [Elevator.Third.tick, TM.step, NTM.toTM, NTM.trace, live]
    exact (Motion.tick L.toTM z n).trans ((congrArg (Elevator.Third.tick L.toTM) ih).trans
      ((tick _).trans (L.trace_add_fun n 1 (fun _ => false) z).symm))

theorem changes (N : NTM k) (z : Physical N) (n : ℕ) :
    Motion.changes (Predict.predictor N) z n = faults N z n := by
  unfold Motion.changes faults
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  exact not_congr (iff_of_eq (congrArg (Motion.calm (Predict.predictor N))
    (frames (NTM.singleTapeSim N) z i)))

theorem physical_step (hk : 1 ≤ k) (hc : Corr N M z c) (step : N.toTM.step c = some d) :
    (NTM.singleTapeSim N).toTM.reachesIn (macroLen k M) z (atStep N z (macroLen k M)) ∧
      Corr N (M+1) (atStep N z (macroLen k M)) d := by
  have go : c.state ≠ N.qhalt := TM.state_ne_qhalt_of_step step
  have finish : N.trace 1 (fun _ => false) c = d :=
    Option.some.inj ((false_step N go).symm.trans step)
  have next : Corr N (M+1) (atStep N z (macroLen k M)) d := by
    rw [← finish]
    exact corr_macroStep_explicit N hk hc go false
  refine ⟨exact_trace (NTM.singleTapeSim N) (macroLen k M) z ?_,next⟩
  change (atStep N z (macroLen k M)).state ≠ SimQ.halt
  rw [next.state]
  exact Sum.inl_ne_inr

/-- At the next RUN boundary the physical work head is back at 0 or 1.
The other two heads have followed one virtual transition. -/
theorem boundary (hc : Corr N M z c) (hd : Corr N (M+1) y d)
    (step : N.toTM.step c = some d) (room : metaAtMost B (viewMeta z)) :
    metaAtMost (B+1) (viewMeta y) := by
  have one : N.toTM.reachesIn 1 c d := .step step .zero
  obtain ⟨hi,_,ho⟩ := room
  change z.input.head ≤ B at hi
  change z.output.head ≤ B at ho
  rw [hc.inputEq] at hi
  rw [hc.outputEq] at ho
  change y.input.head ≤ B+1 ∧ (y.work 0).head ≤ B+1 ∧ y.output.head ≤ B+1
  rw [hd.inputEq,hd.outputEq]
  exact ⟨(N.toTM.input_head_reachesIn_bound one).trans (Nat.succ_le_succ hi),
    hd.headLe.trans (Nat.succ_pos _),
    (N.toTM.output_head_reachesIn_bound one).trans (Nat.succ_le_succ ho)⟩

theorem join_radius {L : TM 1} {a b : Cfg 1 L.Q} (first : L.reachesIn n a b)
    (start : metaAtMost B (viewMeta a)) (fee : B+n ≤ R) (rest : Motion.radius L b m R) :
    Motion.radius L a (n+m) R := by
  intro i hi
  by_cases here : i ≤ n
  · obtain ⟨l,w,r⟩ := Motion.natural first start here
    have le : B+i ≤ R := by omega
    exact ⟨l.trans le,w.trans le,r.trans le⟩
  have offset : i = n + (i-n) := by omega
  have place : Motion.frame L a i = Motion.frame L b (i-n) := by
    calc
      Motion.frame L a i = Motion.frame L a (n+(i-n)) := congrArg _ offset
      _ = Motion.frame L b (i-n) := by
        rw [Motion.frame,Nat.add_comm,Function.iterate_add_apply,Elevator.Third.sim L first]
        rfl
  rw [place]
  exact rest _ (by omega)

end
end CoastlineQ.Own.MacroPath
#print axioms CoastlineQ.Own.MacroPath.exact_trace
#print axioms CoastlineQ.Own.MacroPath.physical_step
#print axioms CoastlineQ.Own.MacroPath.changes
#print axioms CoastlineQ.Own.MacroPath.boundary
#print axioms CoastlineQ.Own.MacroPath.join_radius
