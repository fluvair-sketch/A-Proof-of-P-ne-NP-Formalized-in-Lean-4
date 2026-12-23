import OwnGatherScan

/-! A uniform exception bound from RUN up to (but excluding) the first
SCATTER1 configuration. The number of materialized blocks only occurs
in the duration. Each simulated tape contributes at most four times. -/
namespace CoastlineQ.Own.Gather
open Complexity Complexity.TM Complexity.NTM.SingleTape
open Macro
open scoped Classical
noncomputable section

variable {k M i p : ℕ} {N : NTM k} {z : Physical N} {c : Cfg k N.Q} {w : Fin k → Tape}

private theorem idle (t : Tape) (h : ∀ j, 1 ≤ j → t.cells j ≠ Γ.start) :
    (t.move (idleDir t.read)).read ≠ Γ.start := by
  by_cases s : t.read = Γ.start
  · rw [idleDir_right_of_start s]
    exact h (t.head+1) (Nat.succ_pos _)
  rw [idleDir,ite_eq_right s]
  exact s

private theorem echo (t : Tape) (h : ∀ j, 1 ≤ j → t.cells j ≠ Γ.start) (d : Dir3) :
    t.writeAndMove (readBackWrite t.read).toΓ d = t.move d := by
  by_cases a : t.head = 0
  · show (t.write _).move d = t.move d
    rw [Tape.write,ite_eq_left a]
  exact writeAndMove_readBack t (h t.head (by omega)) d

theorem run (hc : Corr N M z c) (live : c.state ≠ N.qhalt) :
    Scan N c.work M 0 (atStep N z 1) := by
  have clear (j : ℕ) (hj : 1 ≤ j) : (z.work 0).cells j ≠ Γ.start := by
    by_cases a : j < blockStart k (M+1)
    · exact hc.inv.materialized_ne_start hj a
    rw [hc.inv.sentinel j (by omega)]
    decide
  have r := run_step N c.state live false z hc.state
  have work : (atStep N z 1).work 0 = {head := 1, cells := (z.work 0).cells} := by
    unfold atStep
    rw [r]
    change (z.work 0).writeAndMove (readBackWrite (z.work 0).read).toΓ
      (idleDir (z.work 0).read) = _
    rw [echo _ clear]
    have l := hc.headLe
    by_cases zero : (z.work 0).head = 0
    · have st : (z.work 0).read = Γ.start := by rw [Tape.read,zero,hc.inv.cell0]
      rw [idleDir_right_of_start st,Tape.move,zero]
    have off : (z.work 0).read ≠ Γ.start := clear _ (by omega)
    rw [idleDir,ite_eq_right off,Tape.move]
    exact Tape.ext (by change (z.work 0).head = 1; omega) rfl
  refine ⟨?_,by rw [work],hc.inv.cells_congr (by rw [work]),?_,?_⟩
  · unfold atStep
    rw [r]
    exact ⟨_,_,_,_,_,_,_,rfl,rfl,by simp⟩
  · unfold atStep
    rw [r]
    change (z.input.move (idleDir z.input.read)).read ≠ Γ.start
    rw [hc.inputEq]
    exact idle c.input hc.inputWf
  unfold atStep
  rw [r]
  change (z.output.writeAndMove (readBackWrite z.output.read).toΓ (idleDir z.output.read)).read
    ≠ Γ.start
  rw [hc.outputEq,echo _ hc.outputWf]
  exact idle c.output hc.outputWf

theorem sweep (hk : 1 ≤ k) (hc : Corr N M z c) (live : c.state ≠ N.qhalt)
    (hi : i ≤ 3*k*M) : Scan N c.work M i (atStep N z (1+i)) := by
  induction i with
  | zero => exact run hc live
  | succ i ih =>
    rw [← Nat.add_assoc,plus N z (1+i) 1]
    exact (ih (by omega)).step hk hi

structure Returning (N : NTM k) (p : ℕ) (z : Physical N) : Prop where
  state : ∃ d, z.state = SimQ.rewind d
  head : (z.work 0).head = p
  clear : ∀ j, 1 ≤ j → j ≤ p → (z.work 0).cells j ≠ Γ.start
  input : z.input.read ≠ Γ.start
  output : z.output.read ≠ Γ.start

theorem sentinel (h : Scan N w M (3*k*M) z) :
    Returning N (3*k*M) (atStep N z 1) := by
  obtain ⟨q,acc,a,b,pos,rf,pending,st,_⟩ := h.state
  have blank : (z.work 0).read = Γ.blank := by
    rw [Tape.read,h.head,← end_cell]
    exact h.inv.sentinel _ le_rfl
  have e := gather_sentinel N false q acc a b pos rf pending z st blank
  have wk : (atStep N z 1).work 0 = (z.work 0).move Dir3.left := by
    unfold atStep
    rw [e]
    have back := writeAndMove_readBack (z.work 0) (by rw [blank]; decide) Dir3.left
    rw [blank] at back
    exact back
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold atStep
    rw [e]
    exact ⟨_,rfl⟩
  · rw [wk,Tape.move]
    change (z.work 0).head-1 = 3*k*M
    rw [h.head]
    omega
  · intro j one le
    rw [wk,Tape.move_cells]
    exact h.inv.materialized_ne_start one (by rw [end_cell]; omega)
  · unfold atStep
    rw [e]
    change (z.input.move (idleDir z.input.read)).read ≠ Γ.start
    rw [idleDir,ite_eq_right h.input]
    exact h.input
  unfold atStep
  rw [e]
  change (z.output.writeAndMove (readBackWrite z.output.read).toΓ (idleDir z.output.read)).read
    ≠ Γ.start
  rw [writeAndMove_readBack _ h.output, idleDir,ite_eq_right h.output]
  exact h.output

theorem Returning.calm (h : Returning N p z) (lt : i < p) :
    Motion.calm (Predict.predictor N) (atStep N z i) := by
  obtain ⟨⟨q,act,out,idr,a,b,flags⟩,st⟩ := h.state
  have e := rewind_sweep_states N false q act out idr a b flags z p st h.head
    h.clear h.input h.output i (Nat.le_of_lt lt)
  unfold atStep
  rw [e]
  exact Predict.rewind N h.input (h.clear (p-i) (by omega) (by omega)) h.output

private theorem insert_three (A : Finset ℕ) (a b c : ℕ) :
    (insert a (insert b (insert c A))).card ≤ A.card+3 := by
  have := Finset.card_insert_le c A
  have := Finset.card_insert_le b (insert c A)
  have := Finset.card_insert_le a (insert b (insert c A))
  omega

/-- RUN, the blank sentinel, and the left-end turn are charged once
each. The remaining exceptions are covered by the four offsets of
each original head marker. -/
theorem sharp (hk : 1 ≤ k) (hc : Corr N M z c) (live : c.state ≠ N.qhalt) :
    faults N z (1+3*k*M+1+blockStart k (M+1)) ≤ 4*k+3 := by
  let T := 3*k*M
  let B := 1+T+1
  let S := insert 0 (insert (1+T) (insert (B+T) (marks c.work)))
  apply Macro.count S
  · exact (insert_three (marks c.work) 0 (1+T) (B+T)).trans
      (Nat.add_le_add_right (marks_card c.work) _)
  intro i lt outside
  rw [end_cell] at lt
  change i < B+(1+T) at lt
  simp only [S,Finset.mem_insert,not_or] at outside
  have base : B = 1+T+1 := rfl
  by_cases early : i < 1+T
  · have time : i = 1+(i-1) := by omega
    have inside : i-1 < T := by omega
    have scan := sweep hk hc live (Nat.le_of_lt inside)
    rw [time]
    exact scan.calm hk inside (by rw [← time]; exact outside.2.2.2)
  have offset : i = B+(i-B) := by omega
  have inside : i-B < T := by omega
  have back := sentinel (sweep hk hc live le_rfl)
  rw [offset,plus N z B (i-B),base,plus N z (1+T) 1]
  exact back.calm inside

theorem bound (hk : 1 ≤ k) (hc : Corr N M z c) (live : c.state ≠ N.qhalt) :
    faults N z (1+3*k*M+1+blockStart k (M+1)) ≤ 20*(k+1) := by
  exact (sharp hk hc live).trans (by omega)

end
end CoastlineQ.Own.Gather
#print axioms CoastlineQ.Own.Gather.sharp
#print axioms CoastlineQ.Own.Gather.bound
