import FourthRoute
import FourthRates
import FourthExamples

/-! The same P word, the same original labels and a single real issue enter all assertions here. In particular a forced collision is compatible with a correct answer and with exact joint settlement. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Collision
open Apex (Point)
open unitInterval
open scoped ContinuousMap ComplexConjugate
variable {S : Set Point} {r : ℤ} {b s : Bool} {ε δ : ℝ}

open BarrierRoundTrip.Positive (validPacket)
open BarrierRoundTrip.Positive.Lap (ledger precision fullPrice solved)
open PNP.Replay

theorem positive_iff (x : W) (h : r≠0) :
    let z := middle x
    (forces z r ↔ issue x∈ThreeSAT.language) ∧
    (forces z r ↔ centre∈surface z true) ∧
    (forces z r ↔ ∃! p : ↥(surface z true), witness _ r p=0) ∧
    (forces z r ↔ slots z true=20) ∧
    (forces z r ↔ ¬extensionAt z true r) ∧
    (forces z r ↔ (∀ b, Thread.best (input x) b → target b)) ∧
    (forces z r ↔ BarrierRoundTrip.Positive.yes (input x) (gate z)) ∧
    (forces z r ↔ ∃ w, Scope.Arity.delivered z (gate z) w) ∧
    (forces z r ↔ optimumAt z r 2) ∧
    (¬forces z r ↔ optimumAt z r 0) := by
  dsimp only
  have a : (∀ b, Thread.best (input x) b → target b) ↔ x∈SAT.language := by
    constructor
    · intro f
      obtain ⟨b,p,_⟩ := Thread.max_unique (input x)
      exact (peak p).mp (f _ p)
    exact fun k b p => (peak p).mpr k
  have b : BarrierRoundTrip.Positive.yes (input x) (gate (middle x)) ↔
      ∃ w, Scope.Arity.delivered (middle x) (gate (middle x)) w := by
    rw [←BarrierRoundTrip.Positive.projection]
    exact exists_congr fun _ => (Scope.Arity.public_answer _ _ _).symm
  refine ⟨(number x h).trans (root x).symm,(number x h).trans (represented x).symm,
    (number x h).trans (minimal x h).2,?_,?_,(number x h).trans a.symm,
    (number x h).trans (challenge x).symm,(number x h).trans ((challenge x).symm.trans b),?_,?_⟩
  · rw [number x h,(counts x).2];by_cases v : x∈SAT.language <;> simp [v]
  · rw [number x h,(nonzero _ h).2,pin_slot,not_not]
  · rw [number x h,unique h]
    by_cases v : x∈SAT.language <;> norm_num [exactValue,v]
  · rw [number x h,unique h]
    by_cases v : x∈SAT.language <;> norm_num [exactValue,v]

theorem price (x : W) (h : r≠0) (f : W → W) :
    (discount f x ↔ forces (middle x) r ∧ issue x∉solved f) ∧
    (discount f x → optimumAt (middle x) r 2) ∧
    (ledger f (issue x)).total (precision (issue x))=fullPrice (issue x) := by
  refine ⟨by rw [precise,number x h],?_,
    (BarrierRoundTrip.Positive.Lap.settle f (issue x)).2.2.2.2.2.1⟩
  intro g
  rw [unique h]
  simp [exactValue,((precise _ _).mp g).1]

theorem remaining :
    PNP.ArithmeticTransfer.SourceTransfer ↔ ∀ f∈FP, ∃ x,
      (∀ r : ℤ, r≠0 → forces (middle x) r) ∧ issue x∉solved f := by
  rw [Fourth.remaining]
  constructor
  · intro g f p
    obtain ⟨x,_,d⟩ := g f p
    obtain ⟨k,n⟩ := (precise _ _).mp d
    exact ⟨x,fun _ h => (number x h).mpr k,n⟩
  intro g f p
  obtain ⟨x,t,n⟩ := g f p
  have v := (number x (by decide : (2:ℤ)≠0)).mp (t 2 (by decide))
  have d := (precise f x).mpr (And.intro v n : x∈SAT.language ∧ issue x∉solved f)
  exact ⟨x,((exact_side _ _).mp d).1,d⟩

end Collision

end
end KnotRoundTrip.Next.Fourth
