import OwnPublishTrack

/-! Two initialization transitions install the permanent shadow
mark. Two closing transitions return the input to its marker and
publish the decision. No running-time expression depends on the
number of visits to output cell one. -/
namespace CoastlineQ.Own.Publish
open Complexity Complexity.TM
open Pace (raw ready parked)
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j)

theorem start (x : List Bool) :
    (machine A).reachesIn 2 ((machine A).initCfg x) (embed A (A.initCfg x)) := by
  let a : Cfg (j+2) (machine A).Q :=
    ⟨.prepare,ready x,fun _ => parked,parked⟩
  have first : (machine A).step ((machine A).initCfg x)=some a := by
    rw [TM.step,ite_eq_right (show ((machine A).initCfg x).state≠(machine A).qhalt from (marked A).1)]
    rfl
  have other : (ready x).move (moveLeftDir (ready x).read)=raw x := by
    rw [moveLeftDir,ite_eq_right (Tape.init_ofBool_move_right_read_ne_start x)]
    rfl
  have live : (Phase.prepare : Phase A.Q)≠.halt := by intro e;cases e
  have second : (machine A).step a=some (embed A (A.initCfg x)) := by
    simp only [a,TM.step,machine,ite_eq_right live,other]
    refine congrArg some (Cfg.ext rfl rfl ?_ parked_blank)
    apply funext
    apply lanes
    · intro i
      dsimp only [embed]
      rw [on_bank,on_bank]
      exact Pace.down
    · dsimp only [embed]
      rw [on_data,on_data]
      exact Pace.down
    dsimp only [embed]
    rw [on_shadow,on_shadow]
    rfl
  exact .step first (.step second .zero)

private theorem read_vote (b : Bool) :
    (parked.writeAndMove (Γw.ofBool b).toΓ (idleDir parked.read)).cells 1=Γ.ofBool b := by
  rw [Tape.writeAndMove,Tape.move_cells,Γw.ofBool_toΓ]
  change (({head:=1,cells:=(Tape.init []).cells} : Tape).write _).cells _=_
  simp only [Tape.write,Nat.succ_ne_zero,ite_false,Function.update_self]

theorem finish (f : Cfg j A.Q) (h : A.halted f) (one : f.input.head=1)
    (ok : f.input.StartInvariant) :
    ∃ z, (machine A).reachesIn 2 (embed A f) z ∧ (machine A).halted z ∧
      z.input.head=1 ∧ z.output.cells 1=Γ.ofBool (flag f.output) := by
  let v : Cfg (j+2) (machine A).Q :=
    ⟨.vote (flag f.output),f.input.move .left,
      fun i => ((embed A f).work i).writeAndMove Γw.blank.toΓ .right,parked⟩
  have ne := ok.read_ne_start one.ge
  have live : Phase.run f.state (flag f.output)≠Phase.halt := by intro e;cases e
  have first : (machine A).step (embed A f)=some v := by
    simp only [TM.step,machine,embed,ite_eq_right live,ite_eq_left (show f.state=A.qhalt from h),
      moveLeftDir,ite_eq_right ne,parked_blank,v]
  have home : v.input.head=0 := by
    change f.input.head-1=0
    omega
  have mark : v.input.read=Γ.start := by
    rw [Tape.read,home]
    exact (ok.move .left).1
  let z : Cfg (j+2) (machine A).Q :=
    ⟨.halt,v.input.move .right,fun i => (v.work i).writeAndMove Γw.blank.toΓ .right,
      parked.writeAndMove (Γw.ofBool (flag f.output)).toΓ (idleDir parked.read)⟩
  have second : (machine A).step v=some z := by
    have active : v.state≠(machine A).qhalt := by intro e;cases e
    have choice : v.input.read=Γ.start ∧ v.output.read≠Γ.start :=
      ⟨mark,by change parked.read≠Γ.start;decide⟩
    rw [TM.step,ite_eq_right active]
    have st : v.state=Phase.vote (flag f.output) := rfl
    simp only [machine,st,ite_eq_left choice]
    rfl
  exact ⟨z,.step first (.step second .zero),rfl,
    by change v.input.head+1=1; rw [home],read_vote _⟩

theorem simulate {x : List Bool} {t : ℕ} {f : Cfg j A.Q}
    (r : A.reachesIn t (A.initCfg x) f) (h : A.halted f) (one : f.input.head=1) :
    ∃ z, (machine A).reachesIn (t+4) ((machine A).initCfg x) z ∧ (machine A).halted z ∧
      z.input.head=1 ∧ z.output.cells 1=Γ.ofBool (flag f.output) := by
  have ok := reachesIn_startInvariant r (Tape.StartInvariant.init_ofBool _)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil
  obtain ⟨z,tail,stop,head,out⟩ := finish A f h one ok.1
  have u := (machine A).reachesIn_trans (start A x) (lift A Tape.StartInvariant.init_nil r)
  have v := (machine A).reachesIn_trans u tail
  rw [show 2+t+2=t+4 by omega] at v
  exact ⟨_,v,stop,head,out⟩

variable {A} {L : Language} {T : ℕ → ℕ}

theorem publish (h : Pace.Exact L A T) :
    Pace.Exact L (machine A) (fun n => T n+4) := by
  intro x
  obtain ⟨f,r,done,one,yes,no⟩ := h x
  obtain ⟨z,u,s,p,out⟩ := simulate A r done one
  refine ⟨z,u,s,p,fun e => ?_,fun e => ?_⟩
  · rw [out,flag,yes e]
    rfl
  rw [out,flag,no e]
  rfl

end
end CoastlineQ.Own.Publish
#print axioms CoastlineQ.Own.Publish.start
#print axioms CoastlineQ.Own.Publish.finish
#print axioms CoastlineQ.Own.Publish.publish
