import OwnFinishReplay

/-! One real path from the raw checkpoint through the read-high
configuration to halt. Neither a decision hypothesis nor a packet
qualification is required. -/
namespace CoastlineQ.Own.Finish
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (viewMeta viewCell)
open MotionLift (I)
noncomputable section

variable {j t : ℕ} (A : TM j) (pad : ℕ) {f : Cfg j A.Q}

private def tail : I (packetDecisionTM A) (machine A).toTM :=
  let L := I.ofLift (Control.fused cleanupReplayTM (packetDecisionTM A))
  let B := L.comp (I.ofLift (Control.ordinary nativePacketPrepTM _))
  B.comp (I.ofLift (Control.dense (nativePackedCompilerTM A)))

private def writer : I (writePackedVerdictTM j) (machine A).toTM :=
  (I.ofLift (Control.ordinary (packedPacketReplayTM A) (writePackedVerdictTM j))).comp (tail A)

private theorem endState : (writer A).f (writePackedVerdictTM j).qhalt = (machine A).toTM.qhalt :=
  (Control.dense (nativePackedCompilerTM A)).halt

abbrev checkpoint := rawCompilerCheckpoint A (Shore.suffix pad)
abbrev elapsed (t : ℕ) := duration j (Shore.page A pad).length (Shore.total A pad).length t

/-- The high read has a fixed time even if the source did not return
its input head to cell 1. Only the subsequent output rewind varies. -/
theorem joint (r : A.reachesIn t (A.initCfg (Shore.page A pad)) f) (a : A.halted f) :
    ∃ v, (machine A).toTM.reachesIn (elapsed A pad t-5) (checkpoint A pad) v ∧
      v.state=(zones A).readHi ∧ v.input.head=(encodeDesc (machine A)).length+1 ∧
      (v.work 0).head=verdictAddr j ∧ v.output.head=max 1 f.input.head ∧
      (0<t → (v.work 0).cells (verdictAddr j)=(encSymΓ (f.output.cells 1)).1 ∧
        (v.work 0).cells (verdictAddr j+1)=(encSymΓ (f.output.cells 1)).2) ∧
      ∃ z, (machine A).toTM.reachesIn (max 1 f.input.head+4) v z ∧ (machine A).toTM.halted z ∧
        z.input.head=(encodeDesc (machine A)).length+1 ∧ (z.work 0).head=3*j+3 ∧
        z.output.head=1 := by
  let i := (checkpoint A pad).input
  have initial : i.StartInvariant := Tape.StartInvariant.init_ofBool
    (encodeDesc (machine A) ++ Shore.suffix pad)
  have origin : i.head=(encodeDesc (machine A)).length+1 := rfl
  have free : i.read≠Γ.start := initial.read_ne_start (by rw [origin];omega)
  obtain ⟨y,path,halt,inp,workHead,outHead,work,out,wr,or',letters⟩ :=
    replay A i (Shore.page A pad) initial free r a
  let span := (Shore.total A pad).length + (Shore.page A pad).length + 8 + macroPos (j+1) t
  have launch : (machine A).toTM.reachesIn span (checkpoint A pad) ((MotionLift.replay A).embed y) := by
    rw [MotionLift.replay_embed]
    exact (nativePackedCompilerTM A).descOfTM_reachesIn
      (Enter.splice A i (Shore.total A pad) (Shore.page A pad) free path)
  have safe : y.input.read≠Γ.start := by rw [inp];exact free
  have off (k : Fin 1) : (y.work k).read≠Γ.start := by rw [Subsingleton.elim k 0];exact wr
  have idle := phaseTransition_eq_self_of_reads_ne_start safe off or'
  have one : (fun _ : Fin 1 => y.work 0) = y.work := by
    funext k
    rw [Subsingleton.elim k 0]
  let v := reading j y.input (y.work 0) y.output
  let B := packedPacketReplayTM A
  let W := writePackedVerdictTM j
  have seek := toRead j y.input (y.work 0) y.output safe work workHead or'
  have seam : (packetDecisionTM A).reachesIn (0+1+(3*j+1)) (phase1Wrap B W y) (phase2Wrap B W v) := by
    apply seqTM_reachesIn_of_reachesIn B W (show B.reachesIn 0 y y from .zero) halt
    rw [idle.1,idle.2.1,idle.2.2]
    unfold verdictCfg at seek
    rw [one] at seek
    exact seek
  have access : (machine A).toTM.reachesIn (span+(0+1+(3*j+1))) (checkpoint A pad)
      ((writer A).embed v) :=
    (machine A).toTM.reachesIn_trans launch ((tail A).transport seam)
  have clock : span+(0+1+(3*j+1)) = elapsed A pad t - 5 := by
    unfold span elapsed
    rw [duration_eq]
    omega
  rw [clock] at access
  have pos : y.input.head=(encodeDesc (machine A)).length+1 := by rw [inp,origin]
  refine ⟨_,access,rfl,pos,rfl,outHead,letters,?_⟩
  obtain ⟨z,finish,stop,input,wh,oh⟩ := fromRead j y.input (y.work 0) y.output safe work out or'
  rw [outHead] at finish
  exact ⟨(writer A).embed z,(writer A).transport finish,
    (congrArg (writer A).f (show z.state=W.qhalt from stop)).trans (endState A),
    (congrArg Tape.head input).trans pos,wh,oh⟩

theorem all_run (r : A.reachesIn t (A.initCfg (Shore.page A pad)) f) (a : A.halted f) :
    ∃ z, (machine A).toTM.reachesIn (elapsed A pad t-1+max 1 f.input.head) (checkpoint A pad) z ∧
      (machine A).toTM.halted z ∧ z.input.head=(encodeDesc (machine A)).length+1 ∧
      (z.work 0).head=3*j+3 ∧ z.output.head=1 ∧ (z.output.cells 1=Γ.one ↔ f.output.cells 1=Γ.one) := by
  obtain ⟨v,go,_,_,_,_,_,z,finish,stop,inp,work,out⟩ := joint A pad r a
  have path := (machine A).toTM.reachesIn_trans go finish
  have clock : elapsed A pad t-5+(max 1 f.input.head+4)=elapsed A pad t-1+max 1 f.input.head := by
    unfold elapsed duration
    omega
  rw [clock] at path
  obtain ⟨s,_,q,p,h,bit⟩ := coarse A pad r a
  have eq := Truth.unique path p stop h
  exact ⟨z,path,stop,inp,work,out,by rw [eq];exact bit⟩

set_option linter.unusedVariables false in
theorem exact_run (pos : 0<t) (r : A.reachesIn t (A.initCfg (Shore.page A pad)) f)
    (a : A.halted f) (one : f.input.head=1) :
    ∃ z, (machine A).toTM.reachesIn
      (duration j (Shore.page A pad).length (Shore.total A pad).length t)
      (rawCompilerCheckpoint A (Shore.suffix pad)) z ∧ (machine A).toTM.halted z ∧
      z.input.head=(encodeDesc (machine A)).length+1 ∧ (z.work 0).head=3*j+3 ∧
      z.output.head=1 ∧ (z.output.cells 1=Γ.one ↔ f.output.cells 1=Γ.one) := by
  have h := all_run A pad r a
  have eq : elapsed A pad t-1+max 1 f.input.head = elapsed A pad t := by
    rw [one,max_self]
    unfold elapsed duration
    omega
  rw [eq] at h
  exact h

theorem read_yes (pos : 0<t) (r : A.reachesIn t (A.initCfg (Shore.page A pad)) f)
    (a : A.halted f) (one : f.input.head=1) (yes : f.output.cells 1=Γ.one) :
    ∃ v, (machine A).toTM.reachesIn
      (duration j (Shore.page A pad).length (Shore.total A pad).length t - 5)
      (rawCompilerCheckpoint A (Shore.suffix pad)) v ∧ viewMeta v=Park.header A ∧
      ∀ i, ink i=viewCell v (high (verdictAddr j) i) := by
  obtain ⟨v,go,state,origin,w,o,letters,_⟩ := joint A pad r a
  rw [one,max_self] at o
  obtain ⟨left,right⟩ := letters pos
  rw [yes] at left right
  refine ⟨v,go,?_,?_⟩
  · rw [viewMeta,state,origin,w,o]
    rfl
  · intro i
    fin_cases i
    · exact right.symm
    · exact left.symm

end
end CoastlineQ.Own.Finish
#print axioms CoastlineQ.Own.Finish.joint
#print axioms CoastlineQ.Own.Finish.all_run
#print axioms CoastlineQ.Own.Finish.exact_run
#print axioms CoastlineQ.Own.Finish.read_yes
