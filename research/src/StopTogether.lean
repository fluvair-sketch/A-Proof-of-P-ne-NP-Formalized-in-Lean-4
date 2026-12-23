import ClockMachine

/-! The two instruments start together and are both stopped at a
chosen wall-clock tick. The alarm reports the duration it was set for.
The stopwatch counts EVERY tick of that same interval, even after a
computation has finished. Neither remaining time nor the first halt
is the stopwatch's final total. -/
namespace BarrierRoundTrip.Together
open Complexity
open Stars (W)
open Weave.OddCube (Corner Filling)
open Preset (oddBit ticks)
open scoped Classical
noncomputable section

structure Interval where
  beginAt : ℕ
  stopAt : ℕ
  valid : beginAt ≤ stopAt

namespace Interval
variable (I : Interval)

def alarm := I.stopAt-I.beginAt
def active (t : ℕ) := I.beginAt ≤ t ∧ t < I.stopAt
def elapsed : ℕ → ℕ
  | 0 => 0
  | t+1 => elapsed t + if I.active t then 1 else 0
def remaining (t : ℕ) := I.stopAt - max t I.beginAt
def stopwatch := I.elapsed I.stopAt

theorem count (t : ℕ) : I.elapsed t=min t I.stopAt-I.beginAt := by
  induction t with
  | zero => simp [elapsed]
  | succ t ih =>
    rw [elapsed,ih,active]
    split <;> omega

theorem starts (t : ℕ) (le : t ≤ I.beginAt) :
    I.elapsed t=0 ∧ I.remaining t=I.alarm := by
  rw [I.count,remaining,alarm]
  omega

theorem step (t : ℕ) (on : I.active t) :
    I.elapsed (t+1)=I.elapsed t+1 ∧ I.remaining t=I.remaining (t+1)+1 := by
  rw [elapsed,ite_eq_left on]
  unfold active at on
  unfold remaining;omega

theorem stops (t : ℕ) (le : I.stopAt ≤ t) :
    I.elapsed t=I.stopwatch ∧ I.remaining t=0 := by
  rw [stopwatch,I.count,I.count,remaining]
  omega

theorem invariant (t : ℕ) : I.remaining t + I.elapsed t=I.alarm := by
  have order := I.valid
  rw [I.count,remaining,alarm];omega

/-- Two independent measurements. Equality is a theorem about the
recurrence above, not a definition of one clock by the other. -/
theorem totals : I.alarm=I.stopwatch := by
  have h := I.invariant I.stopAt
  rw [(I.stops I.stopAt le_rfl).2,Nat.zero_add] at h
  exact h.symm

theorem same_parity : oddBit I.alarm = oddBit I.stopwatch := congrArg oddBit I.totals

theorem all_readings {U : Sort*} (read : ℕ → U) :
    read I.alarm = read I.stopwatch := congrArg read I.totals

theorem in_fibre (y a : W) (i : Corner) :
    Plain.residue y a (ticks I.alarm)=Plain.residue y a (ticks I.stopwatch) ∧
    Preset.word y a (oddBit I.alarm) i = Preset.word y a (oddBit I.stopwatch) i ∧
    Preset.verdict y a (oddBit I.alarm) i = Preset.verdict y a (oddBit I.stopwatch) i :=
  ⟨I.all_readings (fun n => Plain.residue y a (ticks n)),
    I.all_readings (fun n => Preset.word y a (oddBit n) i),
    I.all_readings (fun n => Preset.verdict y a (oddBit n) i)⟩

theorem at_exception {x y h : W} (b : Thread.Built x y) (u : Shores.hole y h) :
    Plain.residue y h (ticks I.alarm)=ticks I.alarm ∧
    Plain.residue y h (ticks I.stopwatch)=ticks I.alarm ∧
    ∀ i, (Preset.word y h (oddBit I.alarm) i ^^^ Preset.word y h (oddBit I.stopwatch) i)=0 := by
  simp only [Plain.spike b u,ite_true,I.totals,BitVec.xor_self,true_and]
  intro i;rfl

/-- At the old preset's bell, the remaining time was zero. The new
alarm measurement is what was programmed, including elapsed ticks. -/
theorem old_bell :
    let w : Preset.Window := ⟨I.beginAt,I.stopAt,I.stopAt,I.valid,le_rfl⟩
    w.remaining=0 ∧ w.elapsed=I.stopwatch ∧ w.period=I.alarm :=
  ⟨Nat.sub_self _,I.totals,rfl⟩

/-- A stopped program stays in its final configuration. The shared
timer continues to the prescribed stop. -/
theorem run_after_halt {n : ℕ} (M : TM n) (z : W) (r : ℕ)
    (early : r ≤ I.alarm) (halt : M.halted (M.runCfg (M.initCfg z) r)) :
    M.runCfg (M.initCfg z) I.stopwatch = M.runCfg (M.initCfg z) r ∧
    I.stopwatch = r + (I.alarm-r) := by
  have split : I.stopwatch=r+(I.alarm-r) := by rw [← I.totals];omega
  refine ⟨?_,split⟩
  rw [split,TM.runCfg_add,TM.runCfg_of_halted M halt]

theorem five :
    let w : Interval := ⟨0,5,by decide⟩
    w.alarm=5 ∧ w.stopwatch=5 ∧ w.remaining 5=0 ∧ w.elapsed 9=5 ∧
      oddBit w.alarm=true ∧ oddBit w.stopwatch=true := by
  simp only [stopwatch,count,remaining,alarm]
  decide
end Interval
end
end BarrierRoundTrip.Together
#print axioms BarrierRoundTrip.Together.Interval.totals
#print axioms BarrierRoundTrip.Together.Interval.in_fibre
#print axioms BarrierRoundTrip.Together.Interval.at_exception
#print axioms BarrierRoundTrip.Together.Interval.run_after_halt
#print axioms BarrierRoundTrip.Together.Interval.five
