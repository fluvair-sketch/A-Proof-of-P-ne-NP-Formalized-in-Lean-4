import OwnFinishWriter

/-! The full packed replay from an arbitrary real input tape, including
its last RUN step. The three head positions at the seam are exact. -/
namespace CoastlineQ.Own.Finish
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native (metaAtMost viewMeta)
noncomputable section

variable {j t : ℕ} (A : TM j)

private theorem beginCorr (i : Tape) (x : List Bool) (hi : i.StartInvariant) :
    Corr (packetReplayTM A).toNTM 0 (packedPacketStart A i x)
      (packetReplayCfg A i (A.retargetCfg (A.initCfg x))) := by
  have empty : (packetReplayCfg A i (A.retargetCfg (A.initCfg x))).work =
      (fun _ => Tape.init []) := by
    funext a
    change (if _ : a.val<j then Tape.init [] else Tape.init [])=Tape.init []
    split <;> rfl
  refine ⟨rfl,Nat.zero_le _,rfl,rfl,?_,?_,hi.2,(Tape.StartInvariant.init_ofBool x).2⟩
  · rw [empty]
    exact simInvAt_init (j+1)
  rw [empty]
  intro _ n pos
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  exact Tape.init_nil_cells_succ m

private theorem stopOutput {y z : Cfg 1 (packedPacketReplayTM A).Q}
    (s : y.state=SimQ.run (packetReplayTM A).toNTM.qhalt)
    (step : (packedPacketReplayTM A).step y = some z) :
    z.output=transitionTape y.output := by
  have live := (packedPacketReplayTM A).state_ne_qhalt_of_step step
  rw [TM.step,ite_eq_right live] at step
  rw [←Option.some.inj step]
  simp only [packedPacketReplayTM,NTM.toTM,NTM.singleTapeSim,simDelta,s,ite_true]
  rfl

theorem replay (i : Tape) (x : List Bool) (hi : i.StartInvariant) (free : i.read≠Γ.start)
    {f : Cfg j A.Q} (r : A.reachesIn t (A.initCfg x) f) (a : A.halted f) :
    ∃ z, (packedPacketReplayTM A).reachesIn (macroPos (j+1) t+1) (packedPacketStart A i x) z ∧
      (packedPacketReplayTM A).halted z ∧ z.input=i ∧ (z.work 0).head=1 ∧
      z.output.head=max 1 f.input.head ∧ (z.work 0).StartInvariant ∧ z.output.StartInvariant ∧
      (z.work 0).read≠Γ.start ∧ z.output.read≠Γ.start ∧
      (0<t →
        (z.work 0).cells (verdictAddr j)=(encSymΓ (f.output.cells 1)).1 ∧
        (z.work 0).cells (verdictAddr j+1)=(encSymΓ (f.output.cells 1)).2) := by
  let N := (packetReplayTM A).toNTM
  have source := packet_replay_from_source A i free (Tape.StartInvariant.init_ofBool x) r
  have room : metaAtMost i.head (viewMeta (packedPacketStart A i x)) :=
    ⟨le_rfl,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨y,path,corr,_,_⟩ := MacroPath.transport N (Nat.succ_pos _) (Macro.price N (Nat.succ_pos _))
    (beginCorr A i x hi) source.1 room
  have time : MacroPath.duration (j+1) 0 t = macroPos (j+1) t := by
    simpa only [macroPos,Nat.zero_add] using MacroPath.positions (j+1) 0 t
  rw [time] at path
  rw [Nat.zero_add] at corr
  have state : y.state = SimQ.run (packetReplayTM A).toNTM.qhalt :=
    corr.state.trans (congrArg SimQ.run a)
  have input : y.input=i := corr.inputEq
  have output : y.output=f.input := corr.outputEq
  obtain ⟨_,hw,ho⟩ := reachesIn_startInvariant path hi (fun _ => Tape.StartInvariant.init_nil)
    (Tape.StartInvariant.init_ofBool x)
  obtain ⟨z,last,halt,inp,short,work,out,wr,or',cells,_⟩ :=
    packedReplay_stop A y state (by rw [input];exact free) (hw 0) ho corr.headLe
  have pos : (z.work 0).head ≠ 0 := by
    intro e
    apply wr
    rw [Tape.read,e]
    exact work.1
  have park : z.output.head=max 1 f.input.head := by
    rw [stopOutput A state last,Visit.park_head _ ho,output]
  refine ⟨z,TM.reachesIn_snoc path last,halt,inp.trans input,by omega,park,work,out,wr,or',?_⟩
  intro positive
  have pair := corr.inv.sym 1 le_rfl positive (Fin.last j)
  rw [cells,verdictAddr_eq]
  rw [source.2] at pair
  exact pair

end
end CoastlineQ.Own.Finish
#print axioms CoastlineQ.Own.Finish.replay
