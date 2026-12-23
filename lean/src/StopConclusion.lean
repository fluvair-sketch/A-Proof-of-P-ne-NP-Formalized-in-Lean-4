import StopCompletion
import ClockConclusion

/-! Conclusions for simultaneous stopping. Durations, feasibility and
a legal negative answer are three different data. One fixed P filter
already gives an unconditional test on the all-negative source slice.
The two side masks below are permissions only: corrected counts include
a port only if it is actually the unique unmatched one. -/
namespace BarrierRoundTrip.Together
open Complexity
open Stars (W vertex)
open Thread (Built Public)
open Shores (SAT3 side repeated)
open Weave.OddCube (Corner)
open Preset (oddBit)
open scoped Classical
noncomputable section

def permits (sideWanted : Bool) (a : W) := decide (side a=sideWanted)

theorem side_tests {x y : W} (b : Built x y) (i : Corner) (n : ℕ) (I : Interval) :
    (answerFits x y i (permits true) n I.alarm I.stopwatch ↔ x ∈ SAT3) ∧
    (answerFits x y i (permits false) n I.alarm I.stopwatch ↔ x ∉ SAT3) := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  have level := (Thread.raw_pair b u).1
  rw [same_interval b u,same_interval b u,permits,permits,decide_eq_true_iff,
    decide_eq_true_iff,← level]
  cases side h <;> simp

/-- A fully truthful rule on every negative source. It never needs
to compute a hard address: just test the all-zero candidate. -/
theorem on_negative {x y : W} (b : Built x y) (i : Corner) (n : ℕ) (I : Interval) :
    (Plain.truthful x y (Thread.standard x) ∧
      answerFits x y i (Thread.standard x) n I.alarm I.stopwatch) ↔ x ∉ SAT3 := by
  rw [truthful_clock b]
  constructor
  · intro yes
    have p : repeated x false ∈ Thread.ports x := Thread.allowed.mpr List.length_replicate
    have h : Shores.hole y (repeated x false) :=
      of_decide_eq_true ((yes _ p).symm.trans (decide_eq_true rfl))
    exact mt (Plain.zero_live b).mpr h.2
  · intro no a _
    have u := (Thread.missing b _).mpr (Thread.zero_case no)
    exact decide_eq_decide.mpr (Thread.singleton b u a).symm

/-- A real P predicate and a public explicit input, with no collapse
assumption. The rule is truthful and corrected closure exists. Even on
this example raw closure still fails. -/
theorem example5 :
    let I : Interval := ⟨0,5,by decide⟩
    let x := SAT.ThreeSAT.fallbackEncoding
    Public Thread.standard ∧ ∃ y, Built x y ∧
      I.alarm=5 ∧ I.stopwatch=5 ∧
      (∀ i n, Plain.truthful x y (Thread.standard x) ∧
        answerFits x y i (Thread.standard x) n I.alarm I.stopwatch ∧
        ¬fits x y i n I.alarm I.stopwatch) := by
  obtain ⟨g,_,good⟩ := Thread.build
  let I : Interval := ⟨0,5,by decide⟩
  let x := SAT.ThreeSAT.fallbackEncoding
  refine ⟨Thread.cheap,g x,good x,Interval.five.1,Interval.five.2.1,fun i n => ?_⟩
  obtain ⟨t,c⟩ := (on_negative (good x) i n I).mpr SAT.ThreeSAT.fallbackEncoding_not_mem_language
  exact ⟨t,c,(collision (good x) i n I).2.2⟩

def uniform (g : W → W) (I : Interval) (i : Corner) (n : ℕ) :=
  ∃ d, Public d ∧ ∀ x, Plain.truthful x (g x) (d x) ∧
    answerFits x (g x) i (d x) n I.alarm I.stopwatch

theorem fixed_target {g : W → W} (fg : g ∈ FP) (ok : ∀ x, Built x (g x))
    (I : Interval) (i : Corner) (n : ℕ) :
    uniform g I i n ↔ Boundary.later ∈ P := by
  rw [Boundary.fixed_language,← Plain.uniform_iff fg ok]
  refine exists_congr fun d => and_congr_right fun _ => forall_congr' fun x => ?_
  exact (truthful_clock (ok x) _ n i I).trans (Plain.works_iff (ok x) _).symm

def raw (g : W → W) (I : Interval) :=
  ∃ x i n, fits x (g x) i n I.alarm I.stopwatch

theorem missing {g : W → W} (ok : ∀ x, Built x (g x)) (I : Interval) :
    ¬raw g I ∧ ((P=NP → raw g I) ↔ P≠NP) := by
  have no : ¬raw g I := fun ⟨x,i,n,e⟩ => (collision (ok x) i n I).2.2 e
  exact ⟨no,⟨fun f eq => no (f eq),fun ne eq => (ne eq).elim⟩⟩

/-- Public entry point. The two facts used in the putative
contradiction have quite different scopes. The conditional statement
for independent totals is sharp in BOTH directions. -/
theorem result :
    ∃ g ∈ FP, (∀ x, Built x (g x)) ∧
      ∀ I : Interval,
        I.alarm=I.stopwatch ∧
        (∀ x i n A B, fits x (g x) i n A B ↔ oddBit A ≠ oddBit B) ∧
        (∀ x h, Shores.hole (g x) h → ∀ j,
          (Preset.word (g x) h (oddBit I.alarm) j ^^^
           Preset.word (g x) h (oddBit I.stopwatch) j)=0) ∧
        ¬raw g I ∧
        ((P=NP → raw g I) ↔ P≠NP) ∧
        ∀ i n, uniform g I i n ↔ Boundary.later ∈ P := by
  obtain ⟨g,fg,b⟩ := Thread.build
  exact ⟨g,fg,b,fun I => ⟨I.totals,fun x => boundary_iff (b x),
    fun x _ u => (I.at_exception (b x) u).2.2,(missing b I).1,(missing b I).2,
    fixed_target fg b I⟩⟩
end
end BarrierRoundTrip.Together
#print axioms BarrierRoundTrip.Together.side_tests
#print axioms BarrierRoundTrip.Together.example5
#print axioms BarrierRoundTrip.Together.fixed_target
#print axioms BarrierRoundTrip.Together.missing
#print axioms BarrierRoundTrip.Together.result
