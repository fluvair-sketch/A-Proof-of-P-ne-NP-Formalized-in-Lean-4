import ClockMeaning
import Complexitylib.Models.TuringMachine.OutputSemantics

/-! Physical transition counts. A deadline reads the actual bounded
configuration. A stopwatch records the earliest halt producing the
requested string. Their outputs agree for every prescribed clock,
including never-halt. No cofinal menu or promise about uniqueness is
used for that fact. -/
namespace BarrierRoundTrip.Preset.Machine
open Complexity
open Stars (W vertex)
open Timing (Signal start watch latched)
open Thread (Built)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {n : ℕ} (M : TM n)

def delivered (z w : W) : Signal := fun t => decide (M.ProducesInTime z w t)
def atBell (z w : W) (t : ℕ) :=
  let c := M.runCfg (M.initCfg z) t
  decide (M.halted c ∧ c.output.HasOutput w)

theorem stable (z w : W) : latched (delivered M z w) := by
  intro i j le
  simp only [delivered,decide_eq_true_eq]
  exact TM.ProducesInTime.mono le

theorem same_run (z w : W) (t : ℕ) :
    atBell M z w t = watch (delivered M z w) t := by
  rw [Timing.same (stable _ _ _)]
  exact decide_eq_decide.mpr (TM.ProducesInTime.iff_runCfg _ _ _ _).symm

theorem incompatible {z u v : W} {s t : ℕ} (a : atBell M z u s=true)
    (b : watch (delivered M z v) t=true) : u=v := by
  rw [same_run,Timing.same (stable _ _ _),delivered,decide_eq_true_iff] at a
  rw [Timing.same (stable _ _ _),delivered,decide_eq_true_iff] at b
  exact TM.ProducesInTime.output_unique a b

theorem guaranteed {f : W → W} {B : ℕ → ℕ} (ok : M.ComputesInTime f B)
    (z : W) {t : ℕ} (bound : B z.length ≤ t) :
    atBell M z (f z) t = true ∧
    ∃ r ≤ t, start (delivered M z (f z))=some r := by
  have hit := TM.ProducesInTime.mono bound (ok.producesInTime z)
  have on := Timing.instant (delivered M z (f z)) t (decide_eq_true hit)
  refine ⟨(same_run M _ _ _).trans on,?_⟩
  rw [Timing.watch,Timing.byTime,decide_eq_true_iff] at on
  exact ⟨on.choose,on.choose_spec.2,on.choose_spec.1⟩

/-- The same public polynomial deadline for every address of y.
No access to h, any candidate's finish time, or a success flag. -/
def width (y : W) := 2*y.length+2+(pairSnd y).length
def budget (d : ℕ) (y : W) := (width y+2)^d
def preset (d : ℕ) (y : W) : Window :=
  ⟨0,budget d y,2*budget d y+1,Nat.zero_le _,by omega⟩
theorem odd (d : ℕ) (y : W) : (preset d y).period%2=1 := by
  unfold Window.period preset;simp
theorem size {y a : W} (v : vertex y a) : (pair y a).length=width y := by
  rw [pair_length,width,Stars.address_length v]

/-- A single actual program for the ordinary loop, if it exists,
can have accurate physical clocks and opposed encoded readouts at h
simultaneously. Only the first comparison is about the machine output. -/
theorem coexist {g : W → W} (ok : ∀ x, Built x (g x)) (ordinary : Plain.Ordinary g) :
    ∃ (n : ℕ) (M : TM n) (f : W → W) (d : ℕ), f ∈ FP ∧
    ∀ x a, vertex (g x) a →
      let y := g x
      let z := pair y a
      let T := (preset d y).readAt
      Plain.answer y a (f z) ∧ Plain.back (Plain.down f z)=z ∧
      atBell M z (f z) T = true ∧ watch (delivered M z (f z)) T = true ∧
      (∃ r ≤ T, start (delivered M z (f z))=some r) ∧
      (∀ i : Corner, alarmBit y a (preset d y) i ≠ elapsedBit y a (preset d y) i ↔
        Plain.spare y a) := by
  obtain ⟨f,hf,_,_,_,all⟩ := ordinary
  obtain ⟨e,n,M,B,fast,growth⟩ := hf
  obtain ⟨d,_,bound⟩ := PNP.ClockBridge.shifted_clock growth
  refine ⟨n,M,f,d,⟨e,n,M,B,fast,growth⟩,fun x a v => ?_⟩
  have le : B (pair (g x) a).length ≤ (preset d (g x)).readAt := by
    rw [size v];exact bound _
  obtain ⟨actual,receipt⟩ := guaranteed M fast _ le
  have replies := (all x).2 a v
  refine ⟨replies.1,replies.2.1,actual,(same_run M _ _ _).symm.trans actual,receipt,?_⟩
  obtain ⟨h,u,_⟩ := Thread.unique (ok x)
  intro i
  exact (Preset.exact (ok x) u _ a i).trans
    ((and_iff_left (odd d (g x))).trans
      ((Thread.singleton (ok x) u a).symm.trans (Plain.spare_iff (ok x).1 a).symm))

end
end BarrierRoundTrip.Preset.Machine
#print axioms BarrierRoundTrip.Preset.Machine.same_run
#print axioms BarrierRoundTrip.Preset.Machine.incompatible
#print axioms BarrierRoundTrip.Preset.Machine.guaranteed
#print axioms BarrierRoundTrip.Preset.Machine.coexist
