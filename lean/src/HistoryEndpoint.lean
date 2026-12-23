import WitnessMask
import Locks
import Visibility
import RotorHistory

/-! # Measurement, matching, and retrievable histories -/
namespace HistoryEndpoint
open PNP LivePairs LiveFork FixedTests OnePoint Tapes Reading ProjectionGap
open scoped Classical
noncomputable section

/-- Exact maximum over no-reuse permutations, not a search claim. -/
theorem balance {I : Type} [Fintype I] (l r : I → Bool) :
    ∃ e : Equiv.Perm I,
      (∀ g : Equiv.Perm I, Visibility.matchCount l r g ≤ Visibility.matchCount l r e) ∧
      Visibility.matchCount l r e +
        Visibility.gap (Finset.univ.filter fun i => l i = true).card
                       (Finset.univ.filter fun i => r i = true).card = Fintype.card I := by
  obtain ⟨e,opt,_⟩ := Visibility.exists_optimal l r
  exact ⟨e,fun g => (Visibility.matches_le _ _ g).trans_eq opt.symm,
    by rw [opt];exact Visibility.complement l r⟩

/-- The observed single bits, the matcher problem and the implicit common
bit are not physically incompatible actions. The difficult direction would
be the NONEXISTENCE of a uniform matcher, not the ability to store two bits. -/
theorem joint :
    (∀ q t u, (record q false t u).1 = (record q true t u).1 ∧
      (record q false t u).2 = (record q true (!t) u).2) ∧
    (∀ q, (∃ t s u v, record q false t u = record q true s v) ↔ yes q) ∧
    (WitnessMask.CommonReader ↔ Matcher) ∧
    (ArithmeticTransfer.SourceTransfer ↔ ¬ Matcher) :=
  ⟨either,compatible,WitnessMask.global_equivalence,criterion⟩

/-- The old rotor supplies a cylinder of compatible left control tapes,
whereas any full and uniformly public wheel must lose a finite subcylinder
inside every cylinder on either side. -/
theorem gap :
    (∀ u : Tapes.Tape, u 0 = true → ∃ v, RotorHistory.good u v) ∧
    (∀ M : Loom, Public M → ∀ b, interior (closure (M.side b)) = ∅) ∧
    (∀ M : Loom, M.pairs.Nonempty → ArithmeticTransfer.SourceTransfer) :=
  ⟨RotorHistory.left_tail,nowhere,fun M => M.source⟩

/-- A single point suffices, but it is still an unproved premise. -/
theorem if_gap {z : Point} (near : z ∈ side OnePoint.pos)
    (fails : ∀ f ∈ Complexity.FP, ∀ g ∈ Complexity.FP, ∃ k,
      ∀ q, profile q k = z k → ReadCost.loses q f g) :
    ArithmeticTransfer.SourceTransfer ∧ Complexity.P ≠ Complexity.NP := by
  have src := ReadCost.one_gap.mpr ⟨z,near,fails⟩
  exact ⟨src,ArithmeticTransfer.separation_of_transfer src⟩
end
end HistoryEndpoint
