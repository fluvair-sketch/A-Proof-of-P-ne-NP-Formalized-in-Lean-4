import SensitivityPair

/-! The lower bound holds without a clock and even with
length-dependent advice. The matching upper bound uses one FP
function of the complete board and the upper ticket. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Finset
variable {S T : Finset ℕ}

def answer (P : Bits → Bits) (n : ℕ) := fun y => P (pair (page n) y)
theorem attained (e : 0<n) :
    restorer n (answer program n) ∧ budget n (answer program n) (8*n+1) ∧
      distance n (start n false) (start n true)=1 ∧
      distance n (answer program n (start n false)) (answer program n (start n true))=8*n+1 := by
  rw [show answer program n=action n from hits n]
  exact ⟨restores e,sharp e,difference e,exact_edge e⟩

theorem growth (e : 0<n) :
    (8*n+1)^2≤(page n).length ∧ (page n).length≤5*(8*n+1)^2 := by
  rw [length]
  constructor <;> nlinarith [show n≤n^2 from Nat.le_self_pow (by decide) n]

theorem public_data (e : 0<n) :
    Elevator.Middle.asks (page n) ∧ emit (page n)∈ThreeSAT.language ∧
      Overall.compress (emit (page n))=page n ∧
      (∀ b s, Gate.count (Gate.occupiedBit false b (page n) s)=20) ∧
      (∀ b, Gate.parity false b (page n) true false false true=false) ∧
      ∀ b, target (page n) true (start n b) := by
  have c := clean n
  have a := active n
  refine ⟨(Overall.verdict _).mpr (Overall.yes _),(success _).mpr c,returns _,
    fun b s => ?_,fun b => ?_,fun b => input_ok e b⟩
  · rw [Gate.counts c];simp [a]
  rw [Bool.eq_false_iff,ne_eq,Gate.raw_parity c];simp [a]

theorem all_scales :
    ∃ P∈FP, ∀ n>0, restorer n (answer P n) ∧ budget n (answer P n) (8*n+1) ∧
      (∀ R, solves n R → seesBoth n R → badEdge n R) ∧
      (∀ k, (∃ R, restorer n R ∧ budget n R k) ↔ 8*n+1≤k) ∧
      (8*n+1)^2≤(page n).length ∧ (page n).length≤5*(8*n+1)^2 :=
  ⟨program,fast,fun _ e => ⟨(attained e).1,(attained e).2.1,fun _ => unavoidable e,
    fun _ => optimum e,growth e⟩⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
