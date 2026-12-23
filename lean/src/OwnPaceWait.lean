import OwnPacePlay

/-! Synchronization at the later of the source halt and unary clock
exhaustion.  The clock keeps advancing past the last ONE, so the
source computation is never interrupted even for short inputs. -/
namespace CoastlineQ.Own.Pace
open Complexity Complexity.TM
open scoped Classical
noncomputable section
variable {j : ℕ} (A : TM j) {g m : ℕ} {w : Work j} {i o : Tape}

theorem marked_head (norm : Reset.marked A) {x : List Bool} {t : ℕ} {f : Cfg j A.Q}
    (run : A.reachesIn t (A.initCfg x) f) (stop : A.halted f) : f.input.head=1 := by
  have go : (A.initCfg x).state≠A.qhalt := norm.1
  have wf : (A.initCfg x).input.StartInvariant := Tape.StartInvariant.init_ofBool x
  generalize A.initCfg x=c at run go wf
  induction run with
  | zero => exact (go stop).elim
  | @step c u n f h r ih =>
    rw [TM.step,ite_eq_right go] at h
    obtain rfl := (Option.some.inj h).symm
    let a := A.δ c.state c.input.read (fun s => (c.work s).read) c.output.read
    by_cases endNow : a.1=A.qhalt
    · have marker := norm.2 _ _ _ _ go endNow
      have dir : a.2.2.2.1=.right :=
        (A.δ_right_of_start c.state c.input.read (fun s => (c.work s).read) c.output.read).1 marker
      have origin : c.input.head=0 := by
        by_contra ne
        exact wf.read_ne_start (by omega) marker
      cases r with
      | zero =>
        change (c.input.move a.2.2.2.1).head=1
        rw [dir,Tape.move,origin]
      | step s _ => exact (A.state_ne_qhalt_of_step s endNow).elim
    exact ih stop endNow (wf.move _)

def drift (w : Work j) : Work j :=
  fun p => (w p).writeAndMove (readBackWrite (w p).read).toΓ .right

def parkedState (w : Work j) (i o : Tape) : Cfg (9+j) (play A).Q :=
  ⟨.inl A.qhalt,i,w,o⟩

theorem tick (clock : w (fuel j)=meter g m) (read : i.read≠Γ.start) :
    (play A).step (parkedState A w i o)=
      some ⟨if m<g then .inl A.qhalt else .inr true,i,drift w,transitionTape o⟩ := by
  have eq : ((w (fuel j)).read=Γ.one) ↔ m<g := by
    rw [clock,meter_read]
    split <;> simp_all
  have idle : i.move (idleDir i.read)=i := transitionInput_eq_self read
  simp only [TM.step,play,parkedState,ite_eq_right Sum.inl_ne_inr,ite_true,eq,idle]
  rfl

theorem wait (clock : w (fuel j)=meter g m) (read : i.read≠Γ.start)
    (safe : o.StartInvariant) :
    ∃ f, (play A).reachesIn (g-m+1) (parkedState A w i o) f ∧ (play A).halted f ∧
      f.input=i ∧ f.output.cells = o.cells := by
  generalize h : g-m=l
  induction l generalizing m w o with
  | zero =>
    have s := tick A (o:=o) clock read
    simp only [show ¬m<g by omega] at s
    exact ⟨_,.step s .zero,rfl,rfl,transitionTape_cells _ safe.2⟩
  | succ l ih =>
    have s := tick A (o:=o) clock read
    simp only [show m<g by omega] at s
    have nxt : drift w (fuel j)=meter g (m+1) := by
      unfold drift
      rw [clock,meter_step]
    have valid : (transitionTape o).StartInvariant := safe.writeAndMove _ _
    obtain ⟨f,u,halt,input,out⟩ := ih nxt valid (by omega)
    exact ⟨f,.step s u,halt,input,out.trans (transitionTape_cells _ safe.2)⟩

def loadWork (w : Work j) : Work j :=
  fun p => (w p).writeAndMove (readBackWrite (w p).read).toΓ
    (if p.val<9 then idleDir (w p).read else moveLeftDir (w p).read)

theorem down :
    parked.writeAndMove (readBackWrite parked.read).toΓ (moveLeftDir parked.read)=Tape.init [] := by
  rw [writeAndMove_readBack _ (by decide)]
  rfl

theorem launch {x : List Bool} (l : Load j x g w i o) :
    (play A).step ⟨(play A).qstart,i,w,o⟩=some (join A (A.initCfg x) (loadWork w)) ∧
      loadWork w (fuel j)=meter g 0 ∧ ∀ r, loadWork w (bank r)=((A.initCfg x).work r) := by
  have left : (ready x).move (moveLeftDir (ready x).read)=raw x := by
    rw [moveLeftDir,ite_eq_right (Tape.init_ofBool_move_right_read_ne_start x)]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [l.input,l.output]
    simp only [TM.step,play,ite_eq_right (show (Sum.inr false : A.Q ⊕ Bool)≠Sum.inr true from fun e => Bool.false_ne_true (Sum.inr.inj e)),
      left,down]
    rfl
  · change transitionTape (w (fuel j))=_
    rw [l.clock,transitionTape_eq_self (meter_start g)]
    rfl
  intro r
  rw [loadWork,ite_eq_right (bank_ge r),l.empty,down]

theorem replay {x : List Bool} (l : Load j x g w i o) (norm : Reset.marked A)
    {t : ℕ} {f : Cfg j A.Q} (r : A.reachesIn t (A.initCfg x) f) (stop : A.halted f) :
    ∃ z, (play A).reachesIn (max t g+2) ⟨(play A).qstart,i,w,o⟩ z ∧ (play A).halted z ∧
      z.input=f.input ∧ z.output.cells=f.output.cells := by
  obtain ⟨s,clock,data⟩ := launch A l
  obtain ⟨v,p,last⟩ := follow A r clock data
  obtain ⟨inp,_,out⟩ := reachesIn_startInvariant r (Tape.StartInvariant.init_ofBool x)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil
  rw [Nat.zero_add] at last
  have read := inp.read_ne_start (marked_head A norm r stop).ge
  obtain ⟨z,tail,halt,input,answer⟩ := wait A last read out
  have eq : join A f v=parkedState A v f.input f.output := by
    simp only [join,parkedState,show f.state=A.qhalt from stop]
  rw [←eq] at tail
  rw [show max t g+2=t+(g-t+1)+1 by omega]
  exact ⟨z,.step s ((play A).reachesIn_trans p tail),halt,input,answer⟩

end
end CoastlineQ.Own.Pace
#print axioms CoastlineQ.Own.Pace.replay
