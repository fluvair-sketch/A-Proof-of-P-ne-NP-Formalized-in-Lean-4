import OwnNoEmitReplay

/-! The phase before the fused handoff is still in cleanup.
After the ordinary replay-to-writer handoff the writer's state
image is forward invariant. Both statements use the interpreted
transition table on the original dense state numbers. -/
namespace CoastlineQ.Own.NoEmit
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open MotionLift (I)
open scoped Classical
noncomputable section

private theorem suffix {M : TM 1} {s t : ℕ} {a b c : Cfg 1 M.Q}
    (pre : M.reachesIn s a b) (all : M.reachesIn t a c) (le : s ≤ t) :
    M.reachesIn (t-s) b c := by
  obtain ⟨u,p,q⟩ := TM.reachesIn_prefix_internal all le
  rw [TM.reachesIn_right_unique pre p]
  exact q

private theorem remains {B M : TM 1} (L : I B M) (endMap : L.f B.qhalt = M.qhalt)
    {t : ℕ} {a b : Cfg 1 M.Q} (run : M.reachesIn t a b)
    (inside : ∃ q, a.state = L.f q) : ∃ q, b.state = L.f q := by
  induction run with
  | zero => exact inside
  | @step a c t b step _ ih =>
    obtain ⟨q,e⟩ := inside
    have live := M.state_ne_qhalt_of_step step
    have go : q ≠ B.qhalt := fun eq => live (e.trans ((congrArg L.f eq).trans endMap))
    have wires : (fun i => (a.work i).read) = (fun _ : Fin 1 => (a.work 0).read) :=
      funext fun i => by rw [Subsingleton.elim i 0]
    rw [TM.step,ite_eq_right live] at step
    apply ih
    rw [← Option.some.inj step]
    simp only [e,wires,L.row _ _ _ _ go]
    exact ⟨_,rfl⟩

private def fused_left (B M : TM 1) : I B (fusedSeqTM B M) where
  f := Sum.inl
  inj := fun _ _ => Sum.inl.inj
  live := fun _ _ => Sum.inl_ne_inr
  row := by
    intro q i w o go
    simp only [fusedSeqTM,ite_eq_right go]

variable {j t s : ℕ} (A : TM j)

private def outer : I (fusedSeqTM cleanupReplayTM (packetDecisionTM A)) (machine A).toTM :=
  (I.ofLift (Control.ordinary nativePacketPrepTM _)).comp
    (I.ofLift (Control.dense (nativePackedCompilerTM A)))

private def writer : I (writePackedVerdictTM j) (machine A).toTM :=
  (I.ofLift (Control.ordinary (packedPacketReplayTM A) (writePackedVerdictTM j))).comp
    (Author.tail A)

private theorem emission {q : (machine A).toTM.Q} (bad : Author.emits A q) :
    ∃ y : (packedPacketReplayTM A).Q, q = (Author.tail A).f (Sum.inl y) := by
  obtain ⟨f,g,d,a,b,rc,lm,mat,e,_⟩ := bad
  exact ⟨SimQ.scatter1 ((packetReplayTM A).toNTM.qhalt,f,g,d,a,b,Author.highSlot j,
    rc,lm,true,mat),e⟩

private def start (i : Tape) (u v : List Bool) :=
  (nativePackedCompilerTM A).descCfg
    (phase1Wrap nativePacketPrepTM (fusedSeqTM cleanupReplayTM (packetDecisionTM A))
      (Enter.prep i u v))

private theorem cleanup (i : Tape) (u v : List Bool) (hi : i.read ≠ Γ.start) :
    ∃ y, (machine A).toTM.reachesIn (u.length+v.length+7) (start A i u v) y ∧
      y.state = (outer A).f (Sum.inl cleanupReplayTM.qhalt) := by
  let M := fusedSeqTM cleanupReplayTM (packetDecisionTM A)
  let L := fused_left cleanupReplayTM (packetDecisionTM A)
  let last : Cfg 1 cleanupReplayTM.Q :=
    ⟨cleanupReplayTM.qhalt,i,fun _ => Tape.init [],Tape.init (v.map Γ.ofBool)⟩
  have edge := phaseTransition_eq_self_of_reads_ne_start (n := 1) hi
    (fun _ => Enter.away u) (Enter.away v)
  have carry := seqTM_reachesIn_of_reachesIn nativePacketPrepTM M
    (show nativePacketPrepTM.reachesIn 0 (Enter.prep i u v) (Enter.prep i u v) from .zero) rfl
    (show M.reachesIn (u.length+v.length+6)
      ⟨M.qstart,transitionInput i,fun _ => transitionTape (Enter.endTape u),
        transitionTape (Enter.endTape v)⟩ (L.embed last) from by
      rw [edge.1,edge.2.1,edge.2.2]
      exact L.transport (Enter.clear i u v hi))
  rw [show 0+1+(u.length+v.length+6) = u.length+v.length+7 by omega] at carry
  exact ⟨_,(nativePackedCompilerTM A).descOfTM_reachesIn carry,rfl⟩

private theorem before (i : Tape) (u v : List Bool) (hi : i.read ≠ Γ.start)
    {q : Cfg 1 (machine A).toTM.Q}
    (r : (machine A).toTM.reachesIn s (start A i u v) q) (early : s ≤ u.length+v.length+7) :
    ¬ Author.emits A q.state := by
  intro bad
  obtain ⟨y,all,st⟩ := cleanup A i u v hi
  obtain ⟨a,enter⟩ := emission A bad
  obtain ⟨b,e⟩ := remains (Author.tail A) (Author.tail_halt A) (suffix r all early)
    ⟨Sum.inl a,enter⟩
  have mix : (outer A).f (Sum.inl cleanupReplayTM.qhalt) = (outer A).f (Sum.inr b) :=
    st.symm.trans e
  exact Sum.inl_ne_inr ((outer A).inj mix)

private theorem after {y : Cfg 1 (packedPacketReplayTM A).Q} (halt : (packedPacketReplayTM A).halted y)
    {q : Cfg 1 (machine A).toTM.Q} (pos : 0 < s)
    (r : (machine A).toTM.reachesIn s ((MotionLift.replay A).embed y) q) :
    ¬ Author.emits A q.state := by
  let B := packedPacketReplayTM A
  let W := writePackedVerdictTM j
  let z : Cfg 1 W.Q := ⟨W.qstart,transitionInput y.input,
    fun i => transitionTape (y.work i),transitionTape y.output⟩
  have edge : (packetDecisionTM A).reachesIn 1 (phase1Wrap B W y) (phase2Wrap B W z) :=
    seqTM_reachesIn_of_reachesIn B W (show B.reachesIn 0 y y from .zero) halt
      (show W.reachesIn 0 z z from .zero)
  have raw : (machine A).toTM.reachesIn 1 ((MotionLift.replay A).embed y)
      ((writer A).embed z) := (Author.tail A).transport edge
  obtain ⟨b,e⟩ := remains (writer A) (Author.tail_halt A) (suffix raw r pos) ⟨z.state,rfl⟩
  intro bad
  obtain ⟨a,hit⟩ := emission A bad
  have mix : (Author.tail A).f (Sum.inr b) = (Author.tail A).f (Sum.inl a) :=
    e.symm.trans hit
  exact Sum.inr_ne_inl ((Author.tail A).inj mix)

theorem from_start (i : Tape) (u x : List Bool) (hi : i.StartInvariant) (free : i.read ≠ Γ.start)
    {f : Cfg j A.Q} (r : A.reachesIn t (A.initCfg x) f) (halt : A.halted f) (no : silent A x)
    {v : Cfg 1 (machine A).toTM.Q} (path : (machine A).toTM.reachesIn s (start A i u x) v) :
    ¬ Author.emits A v.state := by
  by_cases front : s ≤ u.length+x.length+7
  · exact before A i u x free path front
  obtain ⟨y,run,st,_⟩ := Finish.replay A i x hi free r halt
  by_cases middle : s ≤ u.length+x.length+8+macroPos (j+1) t
  · obtain ⟨m,eq⟩ : ∃ m, s = u.length+x.length+8+m := ⟨s-(u.length+x.length+8),by omega⟩
    obtain ⟨b,pre,_⟩ := TM.reachesIn_prefix_internal run
      (show m+1 ≤ macroPos (j+1) t+1 by omega)
    have lifted : (machine A).toTM.reachesIn s (start A i u x) ((MotionLift.replay A).embed b) := by
      rw [eq,MotionLift.replay_embed]
      exact (nativePackedCompilerTM A).descOfTM_reachesIn (Enter.splice A i u x free pre)
    rw [TM.reachesIn_right_unique path lifted]
    exact embedded A (replay A i x hi free r halt no pre)
  have lifted : (machine A).toTM.reachesIn (u.length+x.length+8+macroPos (j+1) t)
      (start A i u x) ((MotionLift.replay A).embed y) := by
    rw [MotionLift.replay_embed]
    exact (nativePackedCompilerTM A).descOfTM_reachesIn (Enter.splice A i u x free run)
  exact after A st (by omega) (suffix lifted path (by omega))

theorem main (pad : ℕ) {f : Cfg j A.Q}
    (r : A.reachesIn t (A.initCfg (Shore.page A pad)) f) (halt : A.halted f)
    (no : ∀ u c, A.reachesIn u (A.initCfg (Shore.page A pad)) c → c.state ≠ A.qhalt →
      Publish.command A c ≠ Γw.one)
    {v : Cfg 1 (machine A).toTM.Q}
    (path : (machine A).toTM.reachesIn s (rawCompilerCheckpoint A (Shore.suffix pad)) v) :
    ¬ Author.emits A v.state := by
  let i := (rawCompilerCheckpoint A (Shore.suffix pad)).input
  have initial : i.StartInvariant := Tape.StartInvariant.init_ofBool
    (encodeDesc (machine A) ++ Shore.suffix pad)
  have origin : i.head = (encodeDesc (machine A)).length+1 := rfl
  have free : i.read ≠ Γ.start := initial.read_ne_start (by rw [origin]; omega)
  exact from_start A i (Shore.total A pad) (Shore.page A pad) initial free r halt no path

end
end CoastlineQ.Own.NoEmit
#print axioms CoastlineQ.Own.NoEmit.main
