import OwnMotionLift
import OwnRadius

/-! The actual checkpoint is the halted preparation state. Entering
the ordinary suffix costs one transition. The fused handoff from
cleanup consumes exactly the first replay step, with no extra idle. -/
namespace CoastlineQ.Own.Enter
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

def endTape (u : List Bool) : Tape :=
  {Tape.init (u.map Γ.ofBool) with head := u.length+1}

theorem away (u : List Bool) : (endTape u).read≠Γ.start :=
  Tape.init_ofBool_cells_ne_start u _ (Nat.succ_pos _)

theorem blank (u : List Bool) (j : ℕ) (l : (endTape u).head<j) :
    (endTape u).cells j=Γ.blank := by
  change u.length+1<j at l
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  exact Tape.init_ofBool_cells_ge u m (by omega)

/-- The counter becomes entirely blank.  The output tape returns to
its marker with all packet cells unchanged. -/
theorem clear (i : Tape) (u v : List Bool) (hi : i.read≠Γ.start) :
    cleanupReplayTM.reachesIn (u.length+v.length+6)
      ⟨cleanupReplayTM.qstart,i,fun _ => endTape u,endTape v⟩
      ⟨cleanupReplayTM.qhalt,i,fun _ => Tape.init [],Tape.init (v.map Γ.ofBool)⟩ := by
  have a := eraseCounter_framed i (endTape u) (endTape v) hi (away v)
    (Tape.StartInvariant.init_ofBool u) (blank u)
  have b := parkShortReplay_framed i (endTape v) hi (Tape.StartInvariant.init_ofBool v)
  have w : ((Tape.init []).move .right).read≠Γ.start := by decide
  have t := phaseTransition_eq_self_of_reads_ne_start (n:=1) hi (fun _ => w) (away v)
  have r := seqTM_reachesIn_of_reachesIn eraseCounterTM parkShortReplayTM a rfl
    (show parkShortReplayTM.reachesIn ((endTape v).head+2)
        ⟨parkShortReplayTM.qstart,transitionInput i,
          fun _ => transitionTape ((Tape.init []).move .right),transitionTape (endTape v)⟩
        (parkShortCfg 2 i (Tape.init []) (Tape.init (v.map Γ.ofBool))) by
      rw [t.1,t.2.1,t.2.2]
      exact b)
  have time : (endTape u).head+1+1+((endTape v).head+2)=u.length+v.length+6 := by
    simp only [endTape]
    omega
  rw [time] at r
  exact r

variable {j : ℕ} (A : TM j)

def prep (i : Tape) (u v : List Bool) : Cfg 1 nativePacketPrepTM.Q :=
  ⟨nativePacketPrepTM.qhalt,i,fun _ => endTape u,endTape v⟩

/-- Transfer any positive-length replay prefix through both splices.
In particular no fictitious configuration at time zero of replay is
asserted to be reachable in the compiled machine. -/
theorem splice (i : Tape) (u v : List Bool) (hi : i.read≠Γ.start)
    {z : Cfg 1 (packedPacketReplayTM A).Q} {t : ℕ}
    (p : (packedPacketReplayTM A).reachesIn (t+1) (packedPacketStart A i v) z) :
    (nativePackedCompilerTM A).reachesIn (u.length+v.length+8+t)
      (phase1Wrap nativePacketPrepTM (fusedSeqTM cleanupReplayTM (packetDecisionTM A)) (prep i u v))
      (phase2Wrap nativePacketPrepTM (fusedSeqTM cleanupReplayTM (packetDecisionTM A))
        (fusedRight cleanupReplayTM (packetDecisionTM A)
          (phase1Wrap (packedPacketReplayTM A) (writePackedVerdictTM j) z))) := by
  let rest := fusedSeqTM cleanupReplayTM (packetDecisionTM A)
  let q := phase1Wrap (packedPacketReplayTM A) (writePackedVerdictTM j) z
  have left := seqTM_reachesIn_phase1Wrap (packedPacketReplayTM A) (writePackedVerdictTM j) p
  have run := fusedSeq_run cleanupReplayTM (packetDecisionTM A) (clear i u v hi) rfl left
  have edge := phaseTransition_eq_self_of_reads_ne_start (n:=1) hi (fun _ => away u) (away v)
  have total := seqTM_reachesIn_of_reachesIn nativePacketPrepTM rest
    (show nativePacketPrepTM.reachesIn 0 (prep i u v) (prep i u v) from .zero) rfl
    (show rest.reachesIn (u.length+v.length+6+(t+1))
      ⟨rest.qstart,transitionInput i,fun _ => transitionTape (endTape u),transitionTape (endTape v)⟩
      (fusedRight cleanupReplayTM (packetDecisionTM A) q) by
        rw [edge.1,edge.2.1,edge.2.2]
        exact run)
  rw [show 0+1+(u.length+v.length+6+(t+1))=u.length+v.length+8+t by omega] at total
  exact total

variable (x : Qualified A) {z : Cfg 1 (packedPacketReplayTM A).Q}

theorem original : (packet A x).cfg.input =
    {Tape.init ((encodeDesc (machine A) ++ Shore.suffix x.val).map Γ.ofBool)
      with head := (encodeDesc (machine A)).length+1} := rfl

theorem input : (packet A x).cfg.input.StartInvariant :=
  Tape.StartInvariant.init_ofBool (encodeDesc (machine A) ++ Shore.suffix x.val)

theorem read : (packet A x).cfg.input.read≠Γ.start :=
  (input A x).read_ne_start (Nat.succ_pos _)

abbrev beginReplay :=
  packedPacketStart A (packet A x).cfg.input ((family A).packet x)

def delay := (Shore.total A x.val).length+length A x+8

theorem budget : delay A x≤2*length A x+6 := by
  have size : length A x=2*(encodeDesc (machine A)).length+2+(Shore.total A x.val).length :=
    pair_length _ _
  unfold delay
  omega

theorem path {t : ℕ} (p : (packedPacketReplayTM A).reachesIn (t+1) (beginReplay A x) z) :
    (machine A).toTM.reachesIn (delay A x+t) (packet A x).cfg ((MotionLift.replay A).embed z) := by
  rw [MotionLift.replay_embed]
  exact (nativePackedCompilerTM A).descOfTM_reachesIn
    (splice A (packet A x).cfg.input (Shore.total A x.val) ((family A).packet x) (read A x) p)

theorem exact_time (h : (packedPacketReplayTM A).step (beginReplay A x)=some z) :
    (machine A).toTM.reachesIn (delay A x) (packet A x).cfg ((MotionLift.replay A).embed z) :=
  path A x (t:=0) (.step h .zero)

theorem enter (h : (packedPacketReplayTM A).step (beginReplay A x)=some z) :
    ∃ r≤3*length A x+12, (machine A).toTM.reachesIn r (packet A x).cfg
      ((MotionLift.replay A).embed z) :=
  ⟨_,(budget A x).trans (by omega),exact_time A x h⟩

theorem first :
    ∃ z, (packedPacketReplayTM A).step (beginReplay A x)=some z ∧
      (machine A).toTM.reachesIn (delay A x) (packet A x).cfg ((MotionLift.replay A).embed z) := by
  have go : (beginReplay A x).state≠(packedPacketReplayTM A).qhalt := Sum.inl_ne_inr
  have step : ∃ z, (packedPacketReplayTM A).step (beginReplay A x)=some z := by
    rw [TM.step,ite_eq_right go]
    exact ⟨_,rfl⟩
  obtain ⟨y,p⟩ := step
  exact ⟨_,p,exact_time A x p⟩

end
end CoastlineQ.Own.Enter
#print axioms CoastlineQ.Own.Enter.input
#print axioms CoastlineQ.Own.Enter.read
#print axioms CoastlineQ.Own.Enter.path
#print axioms CoastlineQ.Own.Enter.enter
#print axioms CoastlineQ.Own.Enter.first
