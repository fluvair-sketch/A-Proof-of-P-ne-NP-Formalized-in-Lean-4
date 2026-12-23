import SpotControl
import SpotLedger

/-! One real positive-packet machine, with a single global polynomial
clock, works at *all* addresses on both unbounded control families.
Its two calls can be made from the same public input and query. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Thread (best)
open Positive.Lap (RunsOn ledger precision fullPrice)
open scoped Classical
noncomputable section

def receipts (f : W → W) (u : W) :=
  pair (f (pair (exactTask (pairFst u)) (pairSnd u)))
       (f (pair (text (pairFst u)) (pairSnd u)))

theorem receipts_fp {f : W → W} (h : f∈FP) : receipts f∈FP := by
  have a := mem_FP_comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP (fast true)) pairSnd_mem_FP) h
  have b := mem_FP_comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP simple_fp) pairSnd_mem_FP) h
  have c := mem_FP_pair a b
  exact c

theorem paid {f : W → W} {D : W → Prop} (run : RunsOn D f) {x : W} (dx : D x) :
    charges f x=(fullPrice x,0) ∧ (ledger f x).total (precision x)=fullPrice x := by
  have no : x∉Positive.Lap.missed f := by
    intro h
    obtain ⟨v,p⟩ := (Positive.Lap.missed_iff _ _).mp h
    exact p (run.2.1.2 x dx _ ((Positive.Lap.probe_yes _).mpr v)).1
  have low := not_lt.mp (mt (Positive.Lap.strict_on_first f x).mp no)
  have m := (Positive.Lap.settle f x).2.2.2.2.2.1
  refine ⟨?_,m⟩
  rw [PNP.Replay.Book.total] at m
  exact Prod.ext (by change (ledger f x).first.price _=fullPrice _; omega)
    (by change (ledger f x).second.price _=0;omega)

def observedAt (f : W → W) (x a : W) :=
  let w := f (pair x a)
  Positive.exhaustive x a w ∧ Positive.sent a w false=2 ∧ Positive.sent a w true=1 ∧
  ∀ n (I : Together.Interval),
    I.alarm=I.stopwatch ∧ ¬Positive.markedLaw (Positive.sent a w) n I.alarm I.stopwatch

theorem report {f : W → W} {D : W → Prop} (run : RunsOn D f) {x a : W} (dx : D x)
    (top : best x a) : observedAt f x a := by
  have v := run.2.1.2 x dx a (Positive.terminal top).1
  have h := Positive.actual_count top v.1
  exact ⟨v,h.1,h.2,fun n I => ⟨I.totals,Positive.sent_law top v.1 n I⟩⟩

namespace Free
def exams (x : W) := ∃ w, x=exactTask (board w) ∨ x=text (board w)
def word (x : W) := if x.take 60=(NameSwap.head true).encode then
    Shape.encode (Shores.span x) ticket else Guard.start x

theorem word_fp : word∈FP := by
  have test := Board.eq_fp (take_mem_FP id_mem_FP (UnaryFn.const 60))
    (constFn_mem_FP (NameSwap.head true).encode)
  have top := Carrier.address_fp id_mem_FP (constFn_mem_FP ticket)
  have u := test.ite_mem_FP top Guard.start_fp
  exact u

theorem focused (z : W) : word (exactTask z)=name z := by
  have e : (exactTask z).take 60=(NameSwap.head true).encode := by
    obtain ⟨a,_,c,_⟩ := replacement true z
    rw [exactTask,a,←c,List.take_left]
  rw [word,ite_eq_left e];rfl

theorem baseline (z : W) : word (text z) = other z := by
  have e : (text z).take 60=reset.encode := by
    obtain ⟨_,b,_,d⟩ := replacement true z
    rw [b,←d,List.take_left]
  have n : reset.encode≠(NameSwap.head true).encode := by decide
  rw [word,ite_eq_right (fun h => n (e.symm.trans h))];rfl

theorem all_best : ∀ x, exams x → best x (word x) := by
  rintro x ⟨w,h|h⟩
  · rw [h,focused];exact peak w
  rw [h,baseline];exact other_peak w

theorem uniform :
    ∃ f, RunsOn exams f ∧ receipts f∈FP ∧ ∀ w, let z := board w
      observedAt f (exactTask z) (name z) ∧ observedAt f (text z) (other z) ∧
      charges f (exactTask z)=charges f (text z) ∧
      charges f (exactTask z)=(fullPrice (exactTask z),0) := by
  obtain ⟨f,r⟩ := Positive.Lap.from_maxima word_fp all_best
  refine ⟨f,r,receipts_fp r.1,fun w => ?_⟩
  let z := board w
  have l : exams (exactTask z) := ⟨w,.inl rfl⟩
  have q : exams (text z) := ⟨w,.inr rfl⟩
  refine ⟨report r l (peak w),report r q (other_peak w),?_,(paid r l).1⟩
  rw [(paid r l).1,(paid r q).1,exactTask]
  simp only [fullPrice,precision,aligned true z]

end Free
end
end KnotRoundTrip.Next.Spot
