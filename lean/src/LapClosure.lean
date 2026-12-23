import LapPartition
import LapMask
import LapLimit

/-! Exact settlement for the two translations. A single bill can be
strictly cheaper iff a real positive query was missed. A second bill
for the SAME replacement pays back exactly the missing amount. No
claim of strict savings on the joint price is made. -/
namespace BarrierRoundTrip.Positive.Lap
open Complexity
open PNP.Replay PNP.ArithmeticTransfer
open Stars (W)
open Shores (span SAT3)
open LapPrice
open scoped Classical
noncomputable section

def precision (x : W) := 4*(3*span x)
def fullPrice (x : W) := precision x * 2^(3*span x)
def ledger (f : W → W) (x : W) := partitionBook (mask f x)
def cheaper (f : W → W) : Language :=
  {x | (ledger f x).first.price (precision x) < fullPrice x}

theorem settle (f : W → W) (x : W) :
    let u := ledger f x
    let q := precision x
    let k := (losses f x).card
    Accurate u q ∧ u.run.F = 0 ∧ u.run.Zhat = diagonalOn (mask f x) ∧
    u.first.price q = q*(2^(3*span x)-k) ∧ u.second.price q = q*k ∧
    u.total q = fullPrice x ∧
    ∀ v : Book (3*span x), Accurate v q → u.total q ≤ v.total q := by
  have opt := tight (mask f x) (by unfold span;omega) (q:=precision x) le_rfl
  have c := bills (mask f x) (precision x)
  rw [counts] at c
  exact ⟨opt.1,(entries _).1,(entries _).2,c.1,c.2.1,c.2.2,opt.2.2⟩

theorem strict_on_first (f : W → W) (x : W) :
    (ledger f x).first.price (precision x) < fullPrice x ↔ x ∈ missed f := by
  obtain ⟨_,_,_,_,right,total,_⟩ := settle f x
  have pos : 0 < precision x := by unfold precision span;omega
  rw [← total,Book.total,Nat.lt_add_right_iff_pos,right,← has_loss]
  exact ⟨fun h => (Nat.pos_of_mul_pos_left h),fun h => Nat.mul_pos pos h⟩

/-- The first charge test can be NP-complete even when reading any
specified entry takes polynomial time. This is unconditional. -/
theorem copy_cost : self ∈ FP ∧ entry self ∈ P ∧ cheaper self = SAT3 ∧
    NPComplete (cheaper self) := by
  have eq : cheaper self = SAT3 := (Set.ext (strict_on_first self)).trans copy_example
  exact ⟨self_fp,entry_P self_fp,eq,by rw [eq];exact SAT.ThreeSAT.NPComplete_language⟩

theorem finite_test (select : (W → W) → Finset W) (fin : stableAtIdeal select) :
    ∃ f, RunsOn (fun x => x ∈ select f) f ∧ fixedAtTop f ∧
      (∀ x ∈ select f, (ledger f x).first.price (precision x) = fullPrice x ∧
        (ledger f x).second.price (precision x) = 0) ∧
      ∀ x h, Thread.best x h → ∀ n (I : Together.Interval),
        ¬markedLaw (sent h (f (pair x h))) n I.alarm I.stopwatch := by
  obtain ⟨f,run,top,ok,fail⟩ := evade select fin
  refine ⟨f,run,top,fun x hx => ?_,fail⟩
  have ge := not_lt.mp (mt (strict_on_first f x).mp (ok x hx))
  have total := (settle f x).2.2.2.2.2.1
  rw [Book.total] at total
  omega

/-- Reuse the existing implication through the real prefix program.
No import of PNP.OpenProblems or PNP.Main. -/
theorem r1_strength : SourceTransfer ↔ P≠NP := by
  refine ⟨separation_of_transfer,fun sep => CheckedMenu.r1.mpr ?_⟩
  obtain ⟨g,fp,ok⟩ := Thread.build
  intro f
  by_contra! wins
  apply sep
  apply Timing.Stage.from_zero fp ok f
  intro x sat
  exact wins _ ((Timing.Stage.active (((ok x).2.1 _).mpr List.length_replicate)).mpr
    ((Plain.zero_live (ok x)).mpr sat))

/-- This is the open quantified assertion, not a discount theorem.
The two sides have the same strength as the original question. -/
theorem criterion :
    (SourceTransfer ↔ ∀ f ∈ FP, ∃ x, x ∈ cheaper f) ∧
    ((∀ f ∈ FP, ∃ x, x ∈ cheaper f) ↔ P≠NP) := by
  have eq (f : W → W) : cheaper f = missed f := Set.ext (strict_on_first f)
  have iff' : (∀ f ∈ FP, ∃ x, x ∈ cheaper f) ↔ P≠NP := by
    simp only [eq]
    exact separates
  exact ⟨r1_strength.trans iff'.symm,iff'⟩

/-- Pin the same input-dependent partition to the original source.
It realizes the minimum. Even if first is smaller, second restores it. -/
theorem source_settlement (s : PNP.Weaving.Supply) (f : W → W) (x : W) :
    let u := joint s (ledger f x)
    let q := precision x
    u.precise q ∧ u.charge q = fullPrice x ∧
    (u.first.price q < fullPrice x ↔ x ∈ missed f) ∧
    u.second.price q = q*(losses f x).card ∧
    ∀ v : Joint s (span x), v.precise q → u.charge q ≤ v.charge q := by
  obtain ⟨ok,_,_,_,right,total,low⟩ := settle f x
  exact ⟨ok,total,strict_on_first f x,right,fun v hv => low v.toBook hv⟩

/-- The uniform success hypothesis yields zero on the second side
and full price on the first. It does not yield a strict saving. -/
theorem under_equality (eq : P=NP) :
    ∃ (s : PNP.Weaving.Supply) (f : W → W), RunsOn (fun _ => True) f ∧
      ∀ x, let u := joint s (ledger f x)
           let q := precision x
           u.precise q ∧ u.first.price q = fullPrice x ∧
           u.second.price q = 0 ∧ u.charge q = fullPrice x := by
  obtain ⟨s⟩ := supply_of_collapse eq
  obtain ⟨f,run⟩ := uniform.mpr eq
  refine ⟨s,f,run,fun x => ?_⟩
  have no : x ∉ missed f := by
    intro bad
    obtain ⟨sat,missedAt⟩ := (missed_iff f x).mp bad
    exact missedAt (run.2.1.2 x trivial _ ((probe_yes x).mpr sat)).1
  obtain ⟨ok,total,less,_,_⟩ := source_settlement s f x
  have ge := not_lt.mp (mt less.mp no)
  rw [Joint.charge] at total
  refine ⟨ok,?_,?_,total⟩ <;> omega

end
end BarrierRoundTrip.Positive.Lap
#print axioms BarrierRoundTrip.Positive.Lap.settle
#print axioms BarrierRoundTrip.Positive.Lap.strict_on_first
#print axioms BarrierRoundTrip.Positive.Lap.copy_cost
#print axioms BarrierRoundTrip.Positive.Lap.finite_test
#print axioms BarrierRoundTrip.Positive.Lap.criterion
#print axioms BarrierRoundTrip.Positive.Lap.source_settlement
#print axioms BarrierRoundTrip.Positive.Lap.under_equality
