import PNPBlueprint.SingleClockPhysicalReplay
import Complexitylib.Models.TuringMachine.Deterministic
import Complexitylib.Models.TuringMachine.Frame

namespace PNPBlueprint.FixedAlternation
open Complexity Complexity.TM
open Complexity.NTM.SingleTape

/-- Reuse the stock one-work simulator only for the short decider replay.
The O(T²) term is evaluated on the short packet, never the padded input. -/
noncomputable def packedPacketReplayTM {k : Nat} (D : TM k) : TM 1 :=
  (NTM.singleTapeSim (packetReplayTM D).toNTM).toTM

noncomputable def packedPacketStart {k : Nat} (D : TM k) (original : Tape)
    (packet : List Bool) : Cfg 1 (packedPacketReplayTM D).Q :=
  { state := .run (packetReplayTM D).toNTM.qstart
    input := original
    work := fun _ => Tape.init []
    output := Tape.init (packet.map Γ.ofBool) }

/-- Constant-position code for the source's verdict cell; the dependent
state of D has no role in its address. -/
def packedVerdict {k : Nat} (work : Tape) : Γ :=
  decSymΓ (work.cells (symCell (k+1) 1 (Fin.last k)))
    (work.cells (symCell (k+1) 1 (Fin.last k) + 1))

private theorem packedStart_corr {k : Nat} (D : TM k) (original : Tape)
    (ha : original.StartInvariant) (packet : List Bool) :
    Corr (packetReplayTM D).toNTM 0 (packedPacketStart D original packet)
      (packetReplayCfg D original (D.retargetCfg (D.initCfg packet))) := by
  have hw : (packetReplayCfg D original (D.retargetCfg (D.initCfg packet))).work =
      (fun _ => Tape.init []) := by
    funext i
    change (if _ : i.val < k then Tape.init [] else Tape.init []) = Tape.init []
    split <;> rfl
  refine ⟨rfl, by exact Nat.zero_le 1, rfl, rfl, ?_, ?_, ha.2,
    (Tape.StartInvariant.init_ofBool packet).2⟩
  · rw [hw]
    exact simInvAt_init (k+1)
  · rw [hw]
    intro j p hp
    change (Tape.init []).cells p = Γ.blank
    simp [Tape.init, show p ≠ 0 by omega]

private theorem packed_readout {k M : Nat} {work : Tape} {w : Fin (k+1) → Tape}
    (hw : SimInvAt (k+1) work w M)
    (hb : ∀ j p, M < p → (w j).cells p = Γ.blank) :
    packedVerdict (k := k) work = (w (Fin.last k)).cells 1 := by
  by_cases hM : 1 ≤ M
  · obtain ⟨h₀,h₁⟩ := hw.sym 1 le_rfl hM (Fin.last k)
    unfold packedVerdict
    rw [h₀,h₁,decSymΓ_encSymΓ (hw.noStart (Fin.last k) 1 le_rfl)]
  · have hm : M = 0 := by omega
    subst M
    unfold packedVerdict
    have ha : blockStart (k+1) 1 ≤ symCell (k+1) 1 (Fin.last k) := by
      simp [symCell] <;> omega
    rw [hw.sentinel _ ha, hw.sentinel _ (ha.trans (Nat.le_succ _)), hb _ _ (by decide)]
    rfl

/-- One genuine short-packet TM1 replay up to the source's halt state, with
the true verdict at a fixed actual work-tape position. No original input
copy and no uncharged writable tape. A separate finalizer must write
the decoded verdict to physical output cell 1. -/
theorem packed_replay_source {k : Nat} (D : TM k) (original : Tape)
    (ha : original.StartInvariant) (ha' : original.read ≠ Γ.start)
    (packet : List Bool) {T : Nat} {cf : Cfg k D.Q}
    (hr : D.reachesIn T (D.initCfg packet) cf) (hh : D.halted cf) :
    ∃ t ≤ T * macroBound (k+1) T, ∃ f : Cfg 1 (packedPacketReplayTM D).Q,
      (packedPacketReplayTM D).reachesIn t (packedPacketStart D original packet) f ∧
      f.state = .run (packetReplayTM D).toNTM.qhalt ∧ f.input = original ∧
      packedVerdict (k := k) (f.work 0) = cf.output.cells 1 ∧
      ∀ (u : Nat) (h : Cfg 1 (packedPacketReplayTM D).Q),
        u ≤ t → (packedPacketReplayTM D).reachesIn u (packedPacketStart D original packet) h →
        (h.work 0).head ≤ T * macroBound (k+1) T ∧
          h.output.head ≤ T * macroBound (k+1) T := by
  let R := packetReplayTM D
  let N := R.toNTM
  let ri := packetReplayCfg D original (D.retargetCfg (D.initCfg packet))
  let rf := packetReplayCfg D original (D.retargetCfg cf)
  have hrun : R.reachesIn T ri rf := (packet_replay_from_source D original ha' (Tape.StartInvariant.init_ofBool packet) hr).1
  have hhalt : R.halted rf := hh
  have htrace : N.trace T (fun _ => false) ri = rf :=
    R.toNTM_trace_of_reachesIn hrun hhalt le_rfl _
  obtain ⟨m,M,F,hcorr,_,hm⟩ :=
    corr_iterate N (by omega) (packedStart_corr D original ha packet) (fun _ => false) T
  have hm' : m ≤ T * macroBound (k+1) T := by simpa using hm
  rw [htrace] at hcorr
  let sim := NTM.singleTapeSim N
  have hdet : sim.Deterministic := NTM.singleTapeSim_deterministic R.toNTM_deterministic
  obtain ⟨t,ht,hphys⟩ := hdet.toTM_reachesIn_trace m (fun i => F i.val)
    (packedPacketStart D original packet)
  refine ⟨t,ht.trans hm',_,hphys,hcorr.state.trans (congrArg SimQ.run (show rf.state = N.qhalt from hh)),hcorr.inputEq,?_,?_⟩
  · rw [packed_readout hcorr.inv hcorr.wbeyond]
    change ((D.retargetCfg cf).work (Fin.last k)).cells 1 = cf.output.cells 1
    rw [retargetCfg_work_last]
  · intro u a hu hrs
    have hw := (packedPacketReplayTM D).work_head_reachesIn_bound hrs 0
    have ho := (packedPacketReplayTM D).output_head_reachesIn_bound hrs
    change (a.work 0).head ≤ 0 + u at hw
    change a.output.head ≤ 0 + u at ho
    exact ⟨hw.trans (by omega),ho.trans (by omega)⟩

theorem packed_replay_source_ready {k : Nat} (D : TM k) (original : Tape)
    (ha : original.StartInvariant) (ha' : original.read ≠ Γ.start)
    (packet : List Bool) {T : Nat} {cf : Cfg k D.Q}
    (hr : D.reachesIn T (D.initCfg packet) cf) (hh : D.halted cf) :
    ∃ t ≤ T * macroBound (k+1) T, ∃ f : Cfg 1 (packedPacketReplayTM D).Q,
      (packedPacketReplayTM D).reachesIn t (packedPacketStart D original packet) f ∧
      f.state = .run (packetReplayTM D).toNTM.qhalt ∧ f.input = original ∧ (f.work 0).head ≤ 1 ∧
      (f.work 0).StartInvariant ∧ f.output.StartInvariant ∧
      packedVerdict (k := k) (f.work 0) = cf.output.cells 1 ∧
      ∀ (u : Nat) (h : Cfg 1 (packedPacketReplayTM D).Q),
        u ≤ t → (packedPacketReplayTM D).reachesIn u (packedPacketStart D original packet) h →
        (h.work 0).head ≤ T * macroBound (k+1) T ∧
          h.output.head ≤ T * macroBound (k+1) T := by
  let R := packetReplayTM D
  let N := R.toNTM
  let ri := packetReplayCfg D original (D.retargetCfg (D.initCfg packet))
  let rf := packetReplayCfg D original (D.retargetCfg cf)
  have hrun : R.reachesIn T ri rf := (packet_replay_from_source D original ha' (Tape.StartInvariant.init_ofBool packet) hr).1
  have hhalt : R.halted rf := hh
  have htrace : N.trace T (fun _ => false) ri = rf :=
    R.toNTM_trace_of_reachesIn hrun hhalt le_rfl _
  obtain ⟨m,M,F,hcorr,_,hm⟩ :=
    corr_iterate N (by omega) (packedStart_corr D original ha packet) (fun _ => false) T
  have hm' : m ≤ T * macroBound (k+1) T := by simpa using hm
  rw [htrace] at hcorr
  let sim := NTM.singleTapeSim N
  have hdet : sim.Deterministic := NTM.singleTapeSim_deterministic R.toNTM_deterministic
  obtain ⟨t,ht,hphys⟩ := hdet.toTM_reachesIn_trace m (fun i => F i.val)
    (packedPacketStart D original packet)
  have hInv := TM.reachesIn_startInvariant hphys ha
    (fun _ => Tape.StartInvariant.init_nil) (Tape.StartInvariant.init_ofBool packet)
  refine ⟨t,ht.trans hm',_,hphys,hcorr.state.trans (congrArg SimQ.run (show rf.state = N.qhalt from hh)),hcorr.inputEq,hcorr.headLe,hInv.2.1 0,hInv.2.2,?_,?_⟩
  · rw [packed_readout hcorr.inv hcorr.wbeyond]
    change ((D.retargetCfg cf).work (Fin.last k)).cells 1 = cf.output.cells 1
    rw [retargetCfg_work_last]
  · intro u a hu hrs
    have hw := (packedPacketReplayTM D).work_head_reachesIn_bound hrs 0
    have ho := (packedPacketReplayTM D).output_head_reachesIn_bound hrs
    change (a.work 0).head ≤ 0 + u at hw
    change a.output.head ≤ 0 + u at ho
    exact ⟨hw.trans (by omega),ho.trans (by omega)⟩


/-- The true seed for root-only certification also handles an empty packed
working region (the first lane stays sentinel blank). -/
theorem packed_replay_source_first_guard_ready {k : Nat} (D : TM k) (original : Tape)
    (ha : original.StartInvariant) (ha' : original.read ≠ Γ.start)
    (packet : List Bool) {T : Nat} {cf : Cfg k D.Q}
    (hr : D.reachesIn T (D.initCfg packet) cf) (hh : D.halted cf)
    (hn : cf.output.cells 1 ≠ Γ.one) :
    ∃ t ≤ T * macroBound (k+1) T, ∃ f : Cfg 1 (packedPacketReplayTM D).Q,
      (packedPacketReplayTM D).reachesIn t (packedPacketStart D original packet) f ∧
      f.state = .run (packetReplayTM D).toNTM.qhalt ∧ f.input = original ∧ (f.work 0).head ≤ 1 ∧
      (f.work 0).StartInvariant ∧ f.output.StartInvariant ∧
      (f.work 0).cells (symCell (k+1) 1 (Fin.last k)) ≠ Γ.one ∧
      ∀ (u : Nat) (h : Cfg 1 (packedPacketReplayTM D).Q),
        u ≤ t → (packedPacketReplayTM D).reachesIn u (packedPacketStart D original packet) h →
        (h.work 0).head ≤ T * macroBound (k+1) T ∧
          h.output.head ≤ T * macroBound (k+1) T := by
  let R := packetReplayTM D
  let N := R.toNTM
  let ri := packetReplayCfg D original (D.retargetCfg (D.initCfg packet))
  let rf := packetReplayCfg D original (D.retargetCfg cf)
  have hrun : R.reachesIn T ri rf := (packet_replay_from_source D original ha' (Tape.StartInvariant.init_ofBool packet) hr).1
  have hhalt : R.halted rf := hh
  have htrace : N.trace T (fun _ => false) ri = rf :=
    R.toNTM_trace_of_reachesIn hrun hhalt le_rfl _
  obtain ⟨m,M,F,hcorr,_,hm⟩ :=
    corr_iterate N (by omega) (packedStart_corr D original ha packet) (fun _ => false) T
  have hm' : m ≤ T * macroBound (k+1) T := by simpa using hm
  rw [htrace] at hcorr
  let sim := NTM.singleTapeSim N
  have hdet : sim.Deterministic := NTM.singleTapeSim_deterministic R.toNTM_deterministic
  obtain ⟨t,ht,hphys⟩ := hdet.toTM_reachesIn_trace m (fun i => F i.val)
    (packedPacketStart D original packet)
  have hInv := TM.reachesIn_startInvariant hphys ha
    (fun _ => Tape.StartInvariant.init_nil) (Tape.StartInvariant.init_ofBool packet)
  refine ⟨t,ht.trans hm',_,hphys,hcorr.state.trans (congrArg SimQ.run (show rf.state = N.qhalt from hh)),hcorr.inputEq,hcorr.headLe,hInv.2.1 0,hInv.2.2,?_,?_⟩
  · by_cases hM : 1 ≤ M
    · obtain ⟨hx,_⟩ := hcorr.inv.sym 1 le_rfl hM (Fin.last k)
      rw [hx]
      have q : (rf.work (Fin.last k)).cells 1 = cf.output.cells 1 := by
        change ((D.retargetCfg cf).work (Fin.last k)).cells 1 = cf.output.cells 1
        rw [retargetCfg_work_last]
      rw [q]
      generalize he : cf.output.cells 1 = v at hn ⊢
      cases v <;> simp_all [encSymΓ]
    · have hm : M=0 := by omega
      subst M
      have ha1 : blockStart (k+1) 1 ≤ symCell (k+1) 1 (Fin.last k) := by
        simp [symCell] <;> omega
      rw [hcorr.inv.sentinel _ ha1]
      decide
  · intro u a hu hrs
    have hw := (packedPacketReplayTM D).work_head_reachesIn_bound hrs 0
    have ho := (packedPacketReplayTM D).output_head_reachesIn_bound hrs
    change (a.work 0).head ≤ 0 + u at hw
    change a.output.head ≤ 0 + u at ho
    exact ⟨hw.trans (by omega),ho.trans (by omega)⟩

private theorem replay_idle_preserves (t : Tape) (ht : t.StartInvariant) :
    t.writeAndMove (readBackWrite t.read).toΓ (idleDir t.read) =
      t.move (idleDir t.read) := by
  by_cases h : t.head = 0
  · simp [Tape.writeAndMove,Tape.write,h]
  · exact writeAndMove_readBack t (ht.2 t.head (by omega)) _

private theorem replay_move_idle_park {t : Tape} (ht : t.StartInvariant) :
    (t.move (idleDir t.read)).read ≠ Γ.start := by
  by_cases hs : t.read = Γ.start
  · rw [idleDir, if_pos hs]
    exact (ht.move .right).2 _ (by simp [Tape.move])
  · rw [idleDir, if_neg hs]
    simpa [Tape.move] using hs

/-- Stock halt step reads back all tape symbols. Its mandatory move at an
origin leaves work and packet physically parked for the verdict phase. -/
theorem packedReplay_stop {k : Nat} (D : TM k)
    (c : Cfg 1 (packedPacketReplayTM D).Q)
    (q : c.state = .run (packetReplayTM D).toNTM.qhalt)
    (hi : c.input.read ≠ Γ.start) (hw : (c.work 0).StartInvariant)
    (ho : c.output.StartInvariant) (hHead : (c.work 0).head ≤ 1) :
    ∃ f, (packedPacketReplayTM D).step c = some f ∧
      (packedPacketReplayTM D).halted f ∧ f.input = c.input ∧
      (f.work 0).head ≤ 1 ∧ (f.work 0).StartInvariant ∧ f.output.StartInvariant ∧
      (f.work 0).read ≠ Γ.start ∧ f.output.read ≠ Γ.start ∧
      (f.work 0).cells = (c.work 0).cells ∧ f.output.head ≤ c.output.head+1 := by
  let w := c.work 0
  let wf := w.move (idleDir w.read)
  let of := c.output.move (idleDir c.output.read)
  let f : Cfg 1 (packedPacketReplayTM D).Q := ⟨.halt,c.input,fun _ => wf,of⟩
  have hwi := replay_idle_preserves w hw
  have hoi := replay_idle_preserves c.output ho
  simp only [Γw.toΓ] at hwi hoi
  have hin : c.input.move (idleDir c.input.read) = c.input := by simp [idleDir,hi,Tape.move]
  have hs : (packedPacketReplayTM D).step c = some f := by
    simp [TM.step,packedPacketReplayTM,NTM.toTM,NTM.singleTapeSim,q,simDelta,
      Γw.toΓ,f,wf,of,w,hoi,hin]
    constructor
    · intro he; cases he
    · funext i
      rw [Subsingleton.elim i 0]
      exact hwi
  have hwh : wf.head ≤ 1 := by
    by_cases ha : w.read = Γ.start
    · have hw0 : w.head = 0 := by
        by_contra hn; exact (hw.2 _ (by omega)) ha
      simp [wf,idleDir,ha,Tape.move,hw0]
    · simpa [wf,idleDir,ha,Tape.move] using hHead
  have hOh : of.head ≤ c.output.head + 1 := by
    by_cases ha : c.output.read = Γ.start <;> simp [of,idleDir,ha,Tape.move]
  exact ⟨f,hs,rfl,rfl,hwh,hw.move _,ho.move _,replay_move_idle_park hw,
    replay_move_idle_park ho,Tape.move_cells _ _,hOh⟩

#print axioms packed_replay_source_ready
#print axioms packedReplay_stop
#print axioms packed_replay_source
end PNPBlueprint.FixedAlternation
