import OwnSliceBankCore

/-! One fixed raw suffix for every selected threshold. All four
families of signals are original inputs of the suffix. Each high
index costs three gates before the final conjunction. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.TM Complexity.CircuitCode
open Quant
open scoped Classical
noncomputable section

theorem tail (P : Packet) (b : ℕ) (C : RawCircuit) {X : Type} (S : Bus.Inputs X)
    (panel : X → Bus.Reading P.D P.w) (time : X → ℕ)
    (bound : ∀ x, time x < 2^(b+b))
    (equal : ∀ k < 2^b, Bus.Has S [] (fun x => (panel x).t/2^b = k))
    (upper : ∀ k < 2^b, Bus.Has S [] (fun x => Slice.Bank.upper P b C k (panel x)))
    (selected : ∀ k < 2^b, Bus.Has S [] (fun x => time x/2^b = k))
    (low : ∀ k < 2^b, Bus.Has S [] (fun x =>
      time x/2^b = k ∧ Slice.Bank.lower P b (time x%2^b) (panel x))) :
    ∃ E : RawCircuit, E.WellFormed S.w ∧ E.length ≤ 4*(2^b+1) ∧
      ∀ x, (Binary.observe E (S.bits x) = true ↔
        inv P C (panel x).t (panel x).m (panel x).a (panel x).v = true ∧
        (panel x).t ≤ time x ∧ ¬ ((panel x).t = time x ∧ (panel x).a = Slice.heads (panel x).m)) := by
  let test (k : ℕ) (x : X) :=
    time x / 2^b = k →
      Slice.Bank.upper P b C k (panel x) ∧
      ((panel x).t / 2^b = k → time x / 2^b = k ∧ Slice.Bank.lower P b (time x%2^b) (panel x))
  have branch (k : ℕ) (h : k < 2^b) : Bus.Calc S [] 3 (test k) :=
    (selected k h).calc.imp ((upper k h).calc.and ((equal k h).calc.imp (low k h).calc))
  have table := Bus.all (P := test) (List.range (2^b)) (fun k h => branch k (List.mem_range.mp h))
  obtain ⟨D,d,result⟩ := table.make (Bus.initial S)
  obtain ⟨E,e,last,read⟩ := Bus.output d.top result
  refine ⟨E,e,?_,fun x => ?_⟩
  · have used := d.fee
    rw [List.length_range,List.length_nil] at used
    omega
  rw [Binary.observe,read x,Option.getD_some]
  refine (show ∀ {p : Prop} {a : Decidable p}, @decide p a = true ↔ p from
    fun {_ _} => decide_eq_true_iff).trans ?_
  rw [← Slice.Bank.split P b C (panel x) (time x)]
  constructor
  · intro checks
    have at_high := checks (time x/2^b) (List.mem_range.mpr (Slice.Bank.quotient b (bound x))) rfl
    exact ⟨at_high.1,fun eq => (at_high.2 eq).2⟩
  rintro ⟨yes,edge⟩ k _ rfl
  exact ⟨yes,fun eq => ⟨rfl,edge eq⟩⟩

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.tail
