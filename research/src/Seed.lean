import LivePairs
import FiniteSplit

/-!
# What would count as a single reproducible anomaly?

The first split of a pair is computed using the FULL observation sequence.
A new pair may move elsewhere; it only needs to survive its predecessor's
first split. The invariant on the family must keep the original labels opposite.
-/
namespace Seed
open LivePairs PNP

abbrev State := {p : Pair // opp p}

theorem separated (a : State) : ∃ k, ¬ same k a.val := by
  have ne : a.val.1 ≠ a.val.2 := by
    intro e
    exact a.property.2 (e ▸ a.property.1)
  exact FiniteSplit.separates _ _ ne

open scoped Classical in
noncomputable def splitAt (a : State) := Nat.find (separated a)

theorem split (a : State) : ¬ same (splitAt a) a.val := by
  classical
  exact Nat.find_spec (separated a)

theorem depth (a : State) (k : ℕ) : same k a.val ↔ k < splitAt a := by
  classical
  constructor
  · intro h
    exact lt_of_not_ge fun le => split a (lower le h)
  · intro h
    by_contra ne
    exact Nat.not_le_of_lt h (Nat.find_min' (separated a) ne)

/-- This is a one-step relation. There is no externally supplied level. -/
def Beats (a b : State) := same (splitAt a) b.val

theorem beats_iff (a b : State) : Beats a b ↔ splitAt a < splitAt b := depth b _

/-- A root and a closed production rule. No effectiveness or complexity of
that rule is inferred by compactness. -/
structure Pump (A : Type) where
  root : A
  point : A → State
  next : A → A
  step : ∀ a, Beats (point a) (point (next a))

namespace Pump
variable {A : Type} (p : Pump A)

def atStep (n : ℕ) : State := p.point ((p.next^[n]) p.root)

theorem increases (n : ℕ) : splitAt (p.atStep n) < splitAt (p.atStep (n+1)) := by
  simp only [atStep,Function.iterate_succ_apply']
  exact (beats_iff _ _).mp (p.step _)

theorem survives (n : ℕ) : same n (p.atStep (n+1)).val := by
  have bound (i : ℕ) : i ≤ splitAt (p.atStep i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i h => exact Nat.succ_le_of_lt (lt_of_le_of_lt h (p.increases i))
  exact (depth _ _).mpr (bound (n+1))

include p

theorem source : ArithmeticTransfer.SourceTransfer := by
  apply levels.mpr
  intro k
  exact ⟨(p.atStep (k+1)).val,(p.atStep (k+1)).property,p.survives k⟩

theorem not_finite : ¬ Finite A := by
  intro ha
  have strict : StrictMono (fun n => splitAt (p.atStep n)) := strictMono_nat_of_lt_succ p.increases
  have inj : Function.Injective (fun n : ℕ => (p.next^[n]) p.root) := by
    intro n m e
    apply strict.injective
    exact congrArg (fun a => splitAt (p.point a)) e
  let _ : Finite ℕ := Finite.of_injective _ inj
  exact _root_.not_finite ℕ
end Pump

theorem converse (h : ArithmeticTransfer.SourceTransfer) : Nonempty (Pump State) := by
  have findNext (a : State) : ∃ b : State, Beats a b := by
    obtain ⟨b,hb,eq⟩ := levels.mp h (splitAt a)
    exact ⟨⟨b,hb⟩,eq⟩
  choose f hf using findNext
  obtain ⟨p,op,_⟩ := levels.mp h 0
  exact ⟨⟨⟨p,op⟩,id,f,hf⟩⟩

/-- Equivalence, not an assertion that the required local rule exists. -/
theorem pump_iff : Nonempty (Pump State) ↔ ArithmeticTransfer.SourceTransfer :=
  ⟨fun ⟨p⟩ => p.source,converse⟩

/-- A whole finite collection, even with arbitrary changes of the other
endpoint, cannot supply the obstruction. -/
theorem finite_obstruction (s : Finset Query) :
    ∃ k, ∀ p : Pair, opp p → same k p → p.1 ∉ s ∧ p.2 ∉ s := by
  obtain ⟨k,h⟩ := FiniteSplit.isolate_finset s
  refine ⟨k,fun p op eq => ?_⟩
  have ne : p.1 ≠ p.2 := fun e => op.2 (e ▸ op.1)
  exact ⟨fun hit => ne (h p.1 hit p.2 eq.symm).symm,fun hit => ne (h p.2 hit p.1 eq)⟩
end Seed
