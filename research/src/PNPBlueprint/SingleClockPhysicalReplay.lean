import Complexitylib.Models.TuringMachine.Lift
import Complexitylib.Models.TuringMachine.UTM.Internal.StepGlue

namespace PNPBlueprint.FixedAlternation
open Complexity Complexity.TM

/-- Read the packet from the physical output tape, leaving the actual input
parked. The simulated decider's mutable output lives on the last work tape.
Every transition uses the original four-symbol alphabet. -/
def packetReplayTM {k : Nat} (D : TM k) : TM (k+1) where
  Q := D.Q
  qstart := D.qstart
  qhalt := D.qhalt
  δ := fun q a w p =>
    let r := (D.retargetOutput).δ q p w Γ.blank
    (r.1, r.2.1, readBackWrite p, idleDir a, r.2.2.2.2.1, r.2.2.2.1)
  δ_right_of_start := by
    intro q a w p
    have hh := (D.retargetOutput).δ_right_of_start q p w Γ.blank
    exact ⟨idleDir_right_of_start, hh.2.1, hh.1⟩

def packetReplayCfg {k : Nat} (D : TM k) (original : Tape)
    (c : Cfg (k+1) (D.retargetOutput).Q) : Cfg (k+1) (packetReplayTM D).Q :=
  { state := c.state, input := original, work := c.work, output := c.input }

private theorem packet_writeback (p : Tape) (hp : p.StartInvariant) (d : Dir3) :
    p.writeAndMove (readBackWrite p.read).toΓ d = p.move d := by
  by_cases h0 : p.head = 0
  · simp [Tape.writeAndMove, Tape.write, h0]
  · exact writeAndMove_readBack p (hp.2 p.head (by omega)) d

private theorem packet_replay_step {k : Nat} (D : TM k) (original : Tape)
    (ha : original.read ≠ Γ.start) {c cf : Cfg (k+1) (D.retargetOutput).Q}
    (hp : c.input.StartInvariant)
    (hs : D.retargetOutput.step c = some cf) :
    (packetReplayTM D).step (packetReplayCfg D original c) =
      some (packetReplayCfg D original cf) := by
  by_cases hh : c.state = D.qhalt
  · change c.state = (D.retargetOutput).qhalt at hh
    simp [TM.step, hh] at hs
  · have hhalt : c.state ≠ (D.retargetOutput).qhalt := hh
    rw [TM.step, if_neg hhalt] at hs
    have hs' := Option.some.inj hs
    rw [← hs']
    have he (d : Dir3) := packet_writeback c.input hp d
    rw [TM.step, if_neg (show (packetReplayCfg D original c).state ≠
      (packetReplayTM D).qhalt from hh)]
    simp only [packetReplayCfg, packetReplayTM, Option.some.injEq, Cfg.mk.injEq]
    apply Cfg.ext
    · rfl
    · simp [idleDir, ha, Tape.move]
    · rfl
    · exact he _

private theorem retarget_step_input_invariant {k : Nat} (D : TM k)
    {c cf : Cfg (k+1) (D.retargetOutput).Q} (hp : c.input.StartInvariant)
    (hs : D.retargetOutput.step c = some cf) : cf.input.StartInvariant := by
  by_cases hh : c.state = (D.retargetOutput).qhalt
  · simp [TM.step, hh] at hs
  · rw [TM.step, if_neg hh] at hs
    have hs' := Option.some.inj hs
    rw [← hs']
    exact hp.move _

/-- No cost hidden in the virtual packet handoff: one actual replay step
per original step, from the explicitly installed packet. This construction
uses k+1 work tapes, so this is not yet the arbitrary-decider TM1 compiler. -/
theorem packet_replay_reachesIn {k : Nat} (D : TM k) (original : Tape)
    (ha : original.read ≠ Γ.start) {t : Nat} {c cf : Cfg (k+1) (D.retargetOutput).Q}
    (hp : c.input.StartInvariant)
    (hr : D.retargetOutput.reachesIn t c cf) :
    (packetReplayTM D).reachesIn t (packetReplayCfg D original c)
      (packetReplayCfg D original cf) := by
  revert hp
  induction hr with
  | zero => intro _; exact .zero
  | step hs _ ih =>
    intro hp
    exact .step (packet_replay_step D original ha hp hs)
      (ih (retarget_step_input_invariant D hp hs))

theorem packet_replay_from_source {k : Nat} (D : TM k) (original : Tape)
    (ha : original.read ≠ Γ.start) {t : Nat} {c cf : Cfg k D.Q}
    (hp : c.input.StartInvariant) (hr : D.reachesIn t c cf) :
    let start := packetReplayCfg D original (D.retargetCfg c)
    let finish := packetReplayCfg D original (D.retargetCfg cf)
    (packetReplayTM D).reachesIn t start finish ∧
      (finish.work (Fin.last k)).cells 1 = cf.output.cells 1 := by
  exact ⟨packet_replay_reachesIn D original ha hp
    (retargetOutput_reachesIn_retargetCfg_frame D hr), by
      change ((D.retargetCfg cf).work (Fin.last k)).cells 1 = _
      rw [retargetCfg_work_last]⟩

#print axioms packet_replay_from_source
end PNPBlueprint.FixedAlternation
