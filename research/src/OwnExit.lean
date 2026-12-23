import OwnMotionLift
import OwnRadius

/-! Continue the original compiled machine from a replay RUN frame
whose simulated state has halted. Count the simulator stop, the
ordinary sequencing step and the framed verdict writer. -/
namespace CoastlineQ.Own.Exit
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open MotionLift (I)
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j)

private def tail : I (packetDecisionTM A) (machine A).toTM :=
  let a := I.ofLift (Control.fused cleanupReplayTM (packetDecisionTM A))
  let b := a.comp (I.ofLift (Control.ordinary nativePacketPrepTM _))
  b.comp (I.ofLift (Control.dense (nativePackedCompilerTM A)))

private theorem endState : (tail A).f (packetDecisionTM A).qhalt = (machine A).toTM.qhalt :=
  (Control.dense (nativePackedCompilerTM A)).halt

theorem finish_bit (y : Cfg 1 (packedPacketReplayTM A).Q)
    (q : y.state = .run (packetReplayTM A).toNTM.qhalt)
    (hi : y.input.read ≠ Γ.start) (hw : (y.work 0).StartInvariant)
    (ho : y.output.StartInvariant) (hHead : (y.work 0).head ≤ 1) :
    ∃ t ≤ y.output.head+3*j+10, ∃ f,
      (machine A).toTM.reachesIn t ((MotionLift.replay A).embed y) f ∧
      (machine A).toTM.halted f ∧
      (f.output.cells 1=Γ.one ↔ packedVerdict (k:=j) (y.work 0)=Γ.one) := by
  obtain ⟨z,move,stop,input,short,work,output,wr,or',cells,head⟩ :=
    packedReplay_stop A y q hi hw ho hHead
  have step : (packedPacketReplayTM A).reachesIn 1 y z := .step move .zero
  have read : z.input.read≠Γ.start := by rw [input];exact hi
  have all (i : Fin 1) : (z.work i).read≠Γ.start := by
    rw [Subsingleton.elim i 0]
    exact wr
  have idle := phaseTransition_eq_self_of_reads_ne_start read all or'
  obtain ⟨u,bill,f,run,done,_,bit⟩ :=
    packedVerdict_framed j z.input (z.work 0) z.output read short work output
  have one : (fun _ : Fin 1 => z.work 0) = z.work := by
    funext i
    rw [Subsingleton.elim i 0]
  unfold verdictCfg at run
  rw [one] at run
  let g := phase2Wrap (packedPacketReplayTM A) (writePackedVerdictTM j) f
  have go : (packetDecisionTM A).reachesIn (1+1+u)
      (phase1Wrap (packedPacketReplayTM A) (writePackedVerdictTM j) y) g := by
    apply seqTM_reachesIn_of_reachesIn (packedPacketReplayTM A) (writePackedVerdictTM j) step stop
    rw [idle.1,idle.2.1,idle.2.2]
    exact run
  have halt : g.state=(packetDecisionTM A).qhalt := (phase2Wrap_halted_iff _ _ f).mpr done
  refine ⟨1+1+u,by omega,(tail A).embed g,(tail A).transport go,
    (congrArg (tail A).f halt).trans (endState A),?_⟩
  change f.output.cells 1=Γ.one ↔ packedVerdict (k:=j) (y.work 0)=Γ.one
  unfold packedVerdict at bit
  rw [cells] at bit
  exact bit

theorem finish (y : Cfg 1 (packedPacketReplayTM A).Q)
    (q : y.state = .run (packetReplayTM A).toNTM.qhalt)
    (hi : y.input.read ≠ Γ.start) (hw : (y.work 0).StartInvariant)
    (ho : y.output.StartInvariant) (hHead : (y.work 0).head ≤ 1) :
    ∃ t ≤ y.output.head+3*j+10, ∃ f,
      (machine A).toTM.reachesIn t ((MotionLift.replay A).embed y) f ∧
      (machine A).toTM.halted f := by
  obtain ⟨t,bound,f,path,halt,_⟩ := finish_bit A y q hi hw ho hHead
  exact ⟨t,bound,f,path,halt⟩

end
end CoastlineQ.Own.Exit
#print axioms CoastlineQ.Own.Exit.finish_bit
#print axioms CoastlineQ.Own.Exit.finish
