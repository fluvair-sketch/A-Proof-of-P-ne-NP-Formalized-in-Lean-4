import OwnPublishSafety
import Complexitylib.Models.TuringMachine.Subroutines.MoveLeftStep

/-! Step-exact retargeting with a shadow of the virtual output head.
The shadow is never erased. Its ONE at physical cell one identifies
the only writes that change the finite control's decision flag. -/
namespace CoastlineQ.Own.Publish
open Complexity Complexity.TM
open Pace (raw ready parked)
open scoped Classical
noncomputable section

def guide (o : Tape) : Tape := ⟨o.head,(parked.write Γ.one).cells⟩
def flag (o : Tape) := decide (o.cells 1=Γ.one)

theorem guide_ok (o : Tape) : (guide o).StartInvariant :=
  (Tape.StartInvariant.init_nil.move .right).write Γw.one

theorem marked_cell (o : Tape) : (guide o).read=Γ.one ↔ o.head=1 := by
  change (parked.write Γ.one).cells o.head=Γ.one ↔ _
  rw [Tape.write,ite_eq_right (by decide : parked.head≠0)]
  change Function.update (Tape.init []).cells 1 Γ.one o.head=Γ.one ↔ _
  by_cases h : o.head=1
  · rw [h,Function.update_self]
    exact iff_of_true rfl rfl
  rw [Function.update_of_ne h]
  apply iff_of_false _ h
  cases o.head with
  | zero => decide
  | succ i => rw [Tape.init_nil_cells_succ];decide

theorem flag_step (o : Tape) (w : Γw) (d : Dir3) :
    update (guide o).read (flag o) w=flag (o.writeAndMove w.toΓ d) := by
  rw [update,flag,flag,Tape.writeAndMove,Tape.move_cells]
  by_cases one : o.head=1
  · rw [ite_eq_left ((marked_cell o).mpr one),Tape.write,one]
    simp only [Nat.succ_ne_zero,ite_false,Function.update_self]
  rw [ite_eq_right (mt (marked_cell o).mp one),Tape.write]
  split
  · rfl
  simp only [Function.update_of_ne (Ne.symm one)]

theorem shadow_step (o : Tape) (w : Γw) (d : Dir3) (wf : o.StartInvariant)
    (safe : o.read=Γ.start → d=Dir3.right) :
    (guide o).writeAndMove (readBackWrite (guide o).read).toΓ (adjust (guide o).read d)=
      guide (o.writeAndMove w.toΓ d) := by
  have same : adjust (guide o).read d=d := by
    unfold adjust
    split
    · next mark =>
      have eq : o.head=0 := by
        by_contra ne
        exact (guide_ok o).read_ne_start (show 1≤o.head by omega) mark
      exact (safe (by rw [Tape.read,eq];exact wf.1)).symm
    rfl
  rw [same,writeAndMove_readBack_of_startInvariant _ (guide_ok o)]
  cases d <;> simp only [Tape.writeAndMove,Tape.move,guide,Tape.write_head]

theorem parked_blank : parked.writeAndMove Γw.blank.toΓ (idleDir parked.read)=parked :=
  transitionTape_eq_self (t:=parked) (by decide)

variable {j : ℕ} (A : TM j)

def embed (c : Cfg j A.Q) : Cfg (j+2) (machine A).Q :=
  ⟨.run c.state (flag c.output),c.input,pack c.work c.output (guide c.output),parked⟩

theorem track {c f : Cfg j A.Q} (wf : c.output.StartInvariant) (h : A.step c=some f) :
    (machine A).step (embed A c)=some (embed A f) := by
  have live := A.state_ne_qhalt_of_step h
  have active : Phase.run c.state (flag c.output)≠Phase.halt := by intro e;cases e
  have ok := (A.δ_right_of_start c.state c.input.read (fun i => (c.work i).read) c.output.read).2.2
  rw [TM.step,ite_eq_right live] at h
  rw [←Option.some.inj h]
  simp only [TM.step,embed,machine,ite_eq_right active,ite_eq_right live,on_bank,on_data,on_shadow]
  refine congrArg some (Cfg.ext ?_ rfl ?_ parked_blank)
  · exact congrArg (Phase.run _) (flag_step _ _ _)
  · apply funext
    apply lanes
    · intro i
      dsimp only
      rw [on_bank,on_bank,on_bank,on_bank]
    · dsimp only
      rw [on_data,on_data,on_data,on_data]
    dsimp only
    rw [on_shadow,on_shadow,on_shadow,on_shadow]
    exact shadow_step _ _ _ wf ok

theorem lift {c f : Cfg j A.Q} {t : ℕ} (wf : c.output.StartInvariant) (r : A.reachesIn t c f) :
    (machine A).reachesIn t (embed A c) (embed A f) := by
  induction r with
  | zero => exact .zero
  | step h _ ih =>
    refine .step (track A wf h) (ih ?_)
    have go := A.state_ne_qhalt_of_step h
    rw [TM.step,ite_eq_right go] at h
    rw [←Option.some.inj h]
    exact wf.writeAndMove _ _

end
end CoastlineQ.Own.Publish
#print axioms CoastlineQ.Own.Publish.track
#print axioms CoastlineQ.Own.Publish.lift
