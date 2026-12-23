import Complexitylib.Models.TuringMachine.Hoare
import Complexitylib.Models.TuringMachine.Tape.Encoding

namespace PNPBlueprint.FixedAlternation
open Complexity Complexity.TM

/-- Wipe the counter in one backward pass from its first blank. -/
def eraseCounterTM : TM 1 where
  Q := Bool
  qstart := false
  qhalt := true
  δ := fun _ i w o =>
    (decide (w 0 = Γ.start), fun _ => Γw.blank, readBackWrite o,
      idleDir i, fun j => moveLeftDir (w j), idleDir o)
  δ_right_of_start := by
    intro q i w o
    exact ⟨idleDir_right_of_start, fun _ => moveLeftDir_right_of_start,
      idleDir_right_of_start⟩

def eraseCfg (q : Bool) (inp work out : Tape) : Cfg 1 eraseCounterTM.Q :=
  ⟨q, inp, fun _ => work, out⟩

private theorem parked_idle_write (t : Tape) (h : t.read ≠ Γ.start) :
    t.writeAndMove (readBackWrite t.read).toΓ (idleDir t.read) = t := by
  rw [writeAndMove_readBack t h]
  simp [idleDir, h, Tape.move]

private theorem eraseStep (inp work out : Tape)
    (hi : inp.read ≠ Γ.start) (ho : out.read ≠ Γ.start) :
    eraseCounterTM.step (eraseCfg false inp work out) =
      some (eraseCfg (decide (work.read = Γ.start)) inp
        (work.writeAndMove Γ.blank (moveLeftDir work.read)) out) := by
  have hp := parked_idle_write out ho
  simp only [Γw.toΓ] at hp
  have hip : inp.move (idleDir inp.read) = inp := by simp [idleDir, hi, Tape.move]
  simp [TM.step, eraseCfg, eraseCounterTM, Γw.toΓ, hp, hip]

private theorem erase_tape_run (inp out : Tape)
    (hi : inp.read ≠ Γ.start) (ho : out.read ≠ Γ.start) :
    ∀ (p : Nat) (work : Tape), work.head = p → work.StartInvariant →
    (∀ j, p < j → work.cells j = Γ.blank) →
    eraseCounterTM.reachesIn (p+1) (eraseCfg false inp work out)
      (eraseCfg true inp ((Tape.init []).move .right) out) := by
  intro p
  induction p with
  | zero =>
    intro work hh hs hblank
    have hread : work.read = Γ.start := by rw [Tape.read, hh]; exact hs.1
    have heq : work = Tape.init [] := by
      apply Tape.ext hh
      funext j
      by_cases h : j = 0
      · subst j; exact hs.1
      · rw [hblank j (by omega)]
        simp [Tape.init, h]
    subst work
    exact .step (by simpa [moveLeftDir, Tape.read, Tape.init, Tape.writeAndMove, Tape.write]
       using eraseStep inp (Tape.init []) out hi ho) .zero
  | succ p ih =>
    intro work hh hs hblank
    have hread : work.read ≠ Γ.start := hs.2 work.head (by omega)
    let work' := work.writeAndMove Γ.blank .left
    have hstep : eraseCounterTM.step (eraseCfg false inp work out) =
        some (eraseCfg false inp work' out) := by
      simpa [hread, moveLeftDir, work'] using eraseStep inp work out hi ho
    have hhead : work'.head = p := by
      simp [work', Tape.writeAndMove, Tape.write, Tape.move, hh]
    have hi' : work'.StartInvariant := (hs.write Γw.blank).move .left
    have hblank' : ∀ j, p < j → work'.cells j = Γ.blank := by
      intro j hj
      by_cases he : j = p+1
      · simp [work', Tape.writeAndMove, Tape.write, Tape.move, hh, he, Function.update_apply]
      · have hb := hblank j (by omega)
        simp [work', Tape.writeAndMove, Tape.write, Tape.move, hh, he, hb, Function.update_apply]
    exact .step hstep (ih work' hhead hi' hblank')

/-- Actual physical erasure: no charge proportional to the original input.
 The original input and packet output remain frozen. -/
theorem eraseCounter_framed (inp work out : Tape)
    (hi : inp.read ≠ Γ.start) (ho : out.read ≠ Γ.start)
    (hw : work.StartInvariant) (hblank : ∀ j, work.head < j → work.cells j = Γ.blank) :
    eraseCounterTM.reachesIn (work.head+1) (eraseCfg false inp work out)
      (eraseCfg true inp ((Tape.init []).move .right) out) :=
  erase_tape_run inp out hi ho _ work rfl hw hblank

/-- Park both short mutable tapes at their true origin markers. The packet
contents survive; the work tape is already blank and at cell 1. -/
def parkShortReplayTM : TM 1 where
  Q := Fin 3
  qstart := 0
  qhalt := 2
  δ := fun q i w o =>
    (if q = 0 ∧ o ≠ Γ.start then 0 else if q = 0 then 1 else 2,
      fun j => readBackWrite (w j), readBackWrite o,
      idleDir i, fun j => if q = 0 then idleDir (w j) else moveLeftDir (w j),
      moveLeftDir o)
  δ_right_of_start := by
    intro q i w o
    exact ⟨idleDir_right_of_start, fun j h => by
      by_cases hq : q = 0 <;> simp [hq, idleDir_right_of_start, moveLeftDir_right_of_start, h],
      moveLeftDir_right_of_start⟩

def parkShortCfg (q : Fin 3) (inp work out : Tape) : Cfg 1 parkShortReplayTM.Q :=
  ⟨q, inp, fun _ => work, out⟩

private theorem packet_return_readback (t : Tape) (h : t.StartInvariant) :
    t.writeAndMove (readBackWrite t.read).toΓ (moveLeftDir t.read) =
      t.move (moveLeftDir t.read) := by
  by_cases h0 : t.head = 0
  · simp [Tape.writeAndMove, Tape.write, h0]
  · exact writeAndMove_readBack t (h.2 t.head (by omega)) _

private theorem parkStep0 (inp work out : Tape) (hi : inp.read ≠ Γ.start)
    (hw : work.read ≠ Γ.start) (ho : out.StartInvariant) :
    parkShortReplayTM.step (parkShortCfg 0 inp work out) =
      some (parkShortCfg (if out.read = Γ.start then 1 else 0) inp work
        (out.move (moveLeftDir out.read))) := by
  have hwi := parked_idle_write work hw
  have hou := packet_return_readback out ho
  have hin : inp.move (idleDir inp.read) = inp := by simp [idleDir, hi, Tape.move]
  simp only [Γw.toΓ] at hwi hou
  by_cases hs : out.read = Γ.start
  · rw [hs] at hou
    simp [TM.step, parkShortReplayTM, parkShortCfg, hs, Γw.toΓ, hwi, hou, hin]
  · simp [TM.step, parkShortReplayTM, parkShortCfg, hs, Γw.toΓ, hwi, hou, hin]

private theorem parkStep1 (inp work out : Tape) (hi : inp.read ≠ Γ.start)
    (hw : work.StartInvariant) (ho : out.StartInvariant) :
    parkShortReplayTM.step (parkShortCfg 1 inp work out) =
      some (parkShortCfg 2 inp (work.move (moveLeftDir work.read))
        (out.move (moveLeftDir out.read))) := by
  have hwi := packet_return_readback work hw
  have hou := packet_return_readback out ho
  have hin : inp.move (idleDir inp.read) = inp := by simp [idleDir, hi, Tape.move]
  simp only [Γw.toΓ] at hwi hou
  simp [TM.step, parkShortReplayTM, parkShortCfg, Γw.toΓ, hwi, hou, hin]

private theorem blankParked_read :
    ((Tape.init ([] : List Γ)).move .right).read = Γ.blank := by decide

private theorem parkShortRun (inp : Tape) (hi : inp.read ≠ Γ.start) :
    ∀ h (out : Tape), out.head = h → out.StartInvariant →
      parkShortReplayTM.reachesIn (h+2)
        (parkShortCfg 0 inp ((Tape.init []).move .right) out)
        (parkShortCfg 2 inp (Tape.init []) {out with head := 0}) := by
  intro h
  induction h with
  | zero =>
    intro out hh hSI
    have hRead : out.read = Γ.start := by rw [Tape.read, hh]; exact hSI.1
    have hStep := parkStep0 inp ((Tape.init []).move .right) out hi
      (by rw [blankParked_read]; decide) hSI
    simp only [hRead, if_pos rfl, moveLeftDir, ↓reduceIte] at hStep
    have hOut : (out.move .right).read ≠ Γ.start :=
      (hSI.move .right).2 _ (by simp [Tape.move])
    have hNext := parkStep1 inp ((Tape.init []).move .right) (out.move .right) hi
      (Tape.StartInvariant.init_nil.move .right) (hSI.move .right)
    have hW : ((Tape.init []).move .right).move
        (moveLeftDir (((Tape.init []).move .right).read)) = Tape.init [] := by
      rw [blankParked_read]
      rfl
    have hO : (out.move .right).move (moveLeftDir (out.move .right).read) =
        {out with head := 0} := by
      rw [moveLeftDir, if_neg hOut]
      simp [Tape.move, hh]
    rw [hW,hO] at hNext
    exact .step hStep (.step hNext .zero)
  | succ h ih =>
    intro out hh hSI
    have hRead : out.read ≠ Γ.start := hSI.2 _ (by omega)
    have hStep := parkStep0 inp ((Tape.init []).move .right) out hi
      (by rw [blankParked_read]; decide) hSI
    simp only [hRead, if_neg, moveLeftDir] at hStep
    have hHead : (out.move .left).head = h := by simp [Tape.move, hh]
    have hr := ih (out.move .left) hHead (hSI.move .left)
    have heq : {out.move .left with head := 0} = {out with head := 0} := by
      exact Tape.ext rfl (Tape.move_cells out .left)
    rw [heq] at hr
    exact .step hStep hr

/-- Reach exactly the packed replay's physical start-tape layout from a
blank parked work tape and a packet at any known head position. -/
theorem parkShortReplay_framed (inp out : Tape)
    (hi : inp.read ≠ Γ.start) (ho : out.StartInvariant) :
    parkShortReplayTM.reachesIn (out.head+2)
      (parkShortCfg 0 inp ((Tape.init []).move .right) out)
      (parkShortCfg 2 inp (Tape.init []) {out with head := 0}) :=
  parkShortRun inp hi out.head out rfl ho

#print axioms parkShortReplay_framed
#print axioms eraseCounter_framed
end PNPBlueprint.FixedAlternation
