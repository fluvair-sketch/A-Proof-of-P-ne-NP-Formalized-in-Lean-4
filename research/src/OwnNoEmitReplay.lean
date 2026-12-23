import OwnNoEmitPhase
import OwnFinish
import OwnPublishSafety

/-! Transport the absence of ONE output commands to the last
virtual work tape and to every reachable register of SCATTER1. -/
namespace CoastlineQ.Own.NoEmit
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open Macro (Physical atStep)
open scoped Classical
noncomputable section

variable {k M t s : ℕ} {N : NTM k} {z y : Physical N} {c f : Cfg k N.Q}

private theorem ending (j : Fin k) (st : z.state = SimQ.run N.qhalt)
    (run : (NTM.singleTapeSim N).toTM.reachesIn s z y) : Quiet j y.state := by
  cases s with
  | zero =>
    have eq : z = y := TM.reachesIn_zero_iff.mp run
    rw [← eq,st]
    trivial
  | succ s =>
    obtain ⟨p,step,rest⟩ := TM.reachesIn_succ_iff.mp run
    have live := (NTM.singleTapeSim N).toTM.state_ne_qhalt_of_step step
    have stop : p.state = SimQ.halt := by
      erw [TM.step,ite_eq_right live] at step
      rw [← Option.some.inj step]
      simp only [NTM.toTM,NTM.singleTapeSim,simDelta,st,↓reduceIte]
    have small : s ≤ 0 := (NTM.singleTapeSim N).toTM.reachesIn_le_halt rest .zero stop
    obtain rfl := Nat.eq_zero_of_le_zero small
    have eq : p = y := TM.reachesIn_zero_iff.mp rest
    rw [← eq,stop]
    trivial

theorem all_steps (j : Fin k) (hc : Corr N M z c) (r : N.toTM.reachesIn t c f)
    (halt : f.state = N.qhalt)
    (no : ∀ u d, N.toTM.reachesIn u c d → d.state ≠ N.qhalt → write N j d ≠ Γw.one)
    (run : (NTM.singleTapeSim N).toTM.reachesIn s z y) : Quiet j y.state := by
  induction t generalizing c M z s with
  | zero =>
    have eq : c = f := TM.reachesIn_zero_iff.mp r
    exact ending j (hc.state.trans (congrArg SimQ.run (eq.symm ▸ halt : c.state = N.qhalt))) run
  | succ t ih =>
    obtain ⟨d,step,tail⟩ := TM.reachesIn_succ_iff.mp r
    have live : c.state ≠ N.qhalt := TM.state_ne_qhalt_of_step step
    by_cases here : s ≤ macroLen k M
    · rw [← MacroPath.endpoint N run]
      exact macro_quiet j hc live (no 0 c .zero live) here
    have hk : 1 ≤ k := Nat.le_trans (Nat.succ_pos j.val) j.isLt
    obtain ⟨first,next⟩ := MacroPath.physical_step hk hc step
    obtain ⟨mid,a,b⟩ := TM.reachesIn_prefix_internal run (show macroLen k M ≤ s by omega)
    have eq : mid = atStep N z (macroLen k M) := TM.reachesIn_right_unique a first
    subst mid
    exact ih next tail (fun u q path => no (u+1) q (.step step path)) b

variable {j : ℕ} (A : TM j)

def silent (x : List Bool) :=
  ∀ u c, A.reachesIn u (A.initCfg x) c → c.state ≠ A.qhalt → Publish.command A c ≠ Γw.one

theorem last_command (i : Tape) (q : Cfg j A.Q) :
    write (packetReplayTM A).toNTM (Fin.last j) (packetReplayCfg A i (A.retargetCfg q)) =
      Publish.command A q := by
  have bank : (fun b : Fin j => ((A.retargetCfg q).work b.castSucc).read) =
      (fun b => (q.work b).read) := by
    funext b
    rw [A.retargetCfg_work_lt q _ b.isLt]
    rfl
  simp only [write,TM.toNTM,packetReplayTM,packetReplayCfg,TM.retargetOutput,Fin.val_last,
    lt_self_iff_false,↓reduceDIte,TM.retargetCfg_state,TM.retargetCfg_input,
    TM.retargetCfg_work_last,bank]

private theorem begin_corr (i : Tape) (x : List Bool) (hi : i.StartInvariant) :
    Corr (packetReplayTM A).toNTM 0 (packedPacketStart A i x)
      (packetReplayCfg A i (A.retargetCfg (A.initCfg x))) := by
  have empty : (packetReplayCfg A i (A.retargetCfg (A.initCfg x))).work =
      (fun _ => Tape.init []) := by
    funext a
    change (if _ : a.val < j then Tape.init [] else Tape.init []) = Tape.init []
    split <;> rfl
  refine ⟨rfl,Nat.zero_le _,rfl,rfl,?_,?_,hi.2,(Tape.StartInvariant.init_ofBool x).2⟩
  · rw [empty]
    exact simInvAt_init (j+1)
  rw [empty]
  intro _ p hp
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  exact Tape.init_nil_cells_succ n

theorem replay (i : Tape) (x : List Bool) (hi : i.StartInvariant) (free : i.read ≠ Γ.start)
    {f : Cfg j A.Q} (r : A.reachesIn t (A.initCfg x) f) (halt : A.halted f) (no : silent A x)
    {v : Cfg 1 (packedPacketReplayTM A).Q}
    (path : (packedPacketReplayTM A).reachesIn s (packedPacketStart A i x) v) :
    Quiet (Fin.last j) v.state := by
  have source := (packet_replay_from_source A i free (Tape.StartInvariant.init_ofBool x) r).1
  refine all_steps (Fin.last j) (begin_corr A i x hi) source halt ?_ path
  intro u d reach live
  have bound : u ≤ t := (packetReplayTM A).reachesIn_le_halt reach source halt
  obtain ⟨q,prefixPath,_⟩ := TM.reachesIn_prefix_internal r bound
  have via := (packet_replay_from_source A i free (Tape.StartInvariant.init_ofBool x) prefixPath).1
  have equal : d = packetReplayCfg A i (A.retargetCfg q) :=
    TM.reachesIn_right_unique (tm := packetReplayTM A) reach via
  subst d
  rw [last_command]
  exact no u q prefixPath live

theorem embedded {v : Cfg 1 (packedPacketReplayTM A).Q} (ok : Quiet (Fin.last j) v.state) :
    ¬ Author.emits A ((MotionLift.replay A).embed v).state := by
  rintro ⟨f,g,d,a,b,rc,lm,mat,e,one⟩
  have hit := (MotionLift.replay A).inj e
  change v.state = _ at hit
  rw [hit] at ok
  exact ok one

end
end CoastlineQ.Own.NoEmit
#print axioms CoastlineQ.Own.NoEmit.all_steps
#print axioms CoastlineQ.Own.NoEmit.last_command
#print axioms CoastlineQ.Own.NoEmit.replay
#print axioms CoastlineQ.Own.NoEmit.embedded
