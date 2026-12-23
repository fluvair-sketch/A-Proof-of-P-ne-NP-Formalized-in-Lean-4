import FourthLedger

/-! One lower-bound family. The first program is unconditionally in FP. Its output is the actual arity-preserving P board, and the new request is public. The two fixed programs printing the whole and pinned formulas use that board only. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open BarrierRoundTrip.Positive.Lap (ledger precision fullPrice)
open PNP.ArithmeticTransfer (SourceTransfer)
def universal (R : W → W) := ∀ x, x∈SAT.language →
  Scope.Arity.delivered (middle x) (gate (middle x)) (R (middle x))

theorem actual_witness :
    SourceTransfer ↔ ∀ R∈FP, ∃ x, x∈SAT.language ∧
      ¬Scope.Arity.delivered (middle x) (gate (middle x)) (R (middle x)) := by
  rw [BarrierRoundTrip.Positive.Lap.r1_strength,Ne,←cost_of_pin]
  push Not
  rfl

theorem theorem_on_boards :
    input∈FP ∧ middle∈FP ∧ (∀ x, input x∈ThreeSAT.language ∧
      middle x=Scope.Arity.word (input x) ∧ Elevator.Middle.asks (middle x)) ∧
    (∀ d, Scope.emit d∈FP ∧ ∀ x,
      Scope.same (Scope.reverse d (middle x)) (board (Tandem.middle x))) ∧
    gate∈FP ∧ question∈FP ∧ NPComplete language ∧
    (∀ x, question (middle x)∈ThreeSAT.language ↔ x∈SAT.language) ∧
    ((∃ H∈FP, adequate H) ↔ P=NP) ∧
    ((∃ H∈FP, Scope.Arity.complete H) ↔ P=NP) ∧
    ((∃ R∈FP, universal R) ↔ P=NP) ∧
    ((∃ J∈FP, commutes J) ↔ P=NP) :=
  ⟨input_fp,first_fp,fun x => ⟨positive x,rfl,asked x⟩,
    fun d => ⟨Scope.both_fp d,fun x => reads x d⟩,gate_fp,question_fp,hard_slot,
    fun x => root x,exact_peak,all,cost_of_pin,recost⟩

theorem contrast (x : W) :
    let z := middle x
    let u := ledger simple (input x)
    let q := precision (input x)
    (slots z false,slots z true)=(20,if x∈SAT.language then 20 else 19) ∧
    (oddSlot z ↔ x∉SAT.language) ∧
    (∀ d : ℤ, d≠0 → (extensionAt z true d ↔ oddSlot z)) ∧
    (∀ h, Thread.best (input x) h → (target h ↔ ¬oddSlot z)) ∧
    u.first.price q=fullPrice (input x) ∧ u.second.price q=0 ∧
    u.total q=fullPrice (input x) ∧
    (∀ f : W → W, discount f x → ¬oddSlot z) := by
  dsimp only
  refine ⟨Prod.ext (counts x).1 (counts x).2,pin_slot x,fun _ d => (nonzero x d).2,?_,
    (settled x).2.1,(settled x).2.2.1,(settled x).2.2.2,?_⟩
  · intro h k;rw [peak k,pin_slot,not_not]
  exact fun f g h => (pin_slot x).mp h ((precise f x).mp g).1

end
end KnotRoundTrip.Next.Fourth
