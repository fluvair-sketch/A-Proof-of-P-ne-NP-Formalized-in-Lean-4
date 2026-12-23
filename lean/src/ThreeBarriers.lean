import ExtraOracle
import RealReturn
import StackLinear
import SparseJoin
import BooleanPanel
import SeparationLists

/-!
The fixed K15 predicate at the three standard barriers.

Use of an oracle is explicit in the types. In particular OracleExport
is NOT assumed or derived from equality of the ordinary classes.
No release theorem and no admission are imported.
-/
namespace BarrierRoundTrip.ThreeBarriers
open Complexity
open Weave.OddCube (Corner Filling)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

theorem same_tag : ExtensionBound.tag = K15Code.f := rfl

theorem same_fold (G : LocalNatural.Block) :
    LocalNatural.total K15Code.f G = SecondExchange.total K15Code.f G := rfl

/-- No advice, no signature test supplied as an extra input. One
public verifier is fixed for all lengths. -/
def PublicForm (L : Language) :=
  ∃ p q V, UniformStack.publicRules V ∧
    ∀ x, x ∈ L ↔ Stack.accepts K15Code.f (Stack.explicit p q V x)

theorem explicit_level (L : Language) : PublicForm L ↔ L ∈ SigmaP 2 :=
  (Stack.class_iff SecondExchange.odd_k15 L).symm

theorem public_round_trip (equal : P = NP) (L : Language) : PublicForm L ↔ L ∈ P := by
  rw [explicit_level,collapse_levels equal 2]

/-- A possible attempted exit. Allow a free ordinary PH side language
of the return algorithm's choice. It may depend on B and L. -/
def OracleExport (U : BooleanOracle) :=
  ∀ (B : BooleanOracle) (L : Language), (∀ x, B (false::x) = U x) →
    AccessGap.represents B L → Relative.both B L →
      ∃ H ∈ PH, Relative.fast (ExtraOracle.plus B H) L

theorem forbidden_export (U : BooleanOracle) : ¬ OracleExport U := by
  obtain ⟨B,L,side,rep,both,_,out,_⟩ := ExtraOracle.side_and_stack U
  intro produce
  obtain ⟨H,ph,h⟩ := produce B L side rep both
  exact out H ph h

/-- This would be a valid reductio if the conditional transfer were
proved independently. The mere PH collapse has not supplied it. -/
theorem proposed_exit (U : BooleanOracle) : ((P = NP) → OracleExport U) ↔ P ≠ NP :=
  ⟨fun lift he => forbidden_export U (lift he),fun ne he => (ne he).elim⟩

/-- The projected property is not large at the standard threshold and
accepts a fixed family of equality-and-zero tests at every input size. -/
theorem natural_test (m : ℕ → ℕ) (poly : ∃ d N : ℕ, ∀ n ≥ N, m n ≤ n^d) :
    (∀ c : ℕ, ∃ b, ∀ n ≥ b, Fintype.card (Stack.Good K15Code.f (m n) n) *
      2^(c*(m n+n+6)) < Fintype.card (Stack.Tables (m n) n)) ∧
    ∀ m n, Stack.accepts K15Code.f (Stack.E m n) :=
  ⟨Stack.small_poly SecondExchange.odd_k15 m poly,Stack.simple_accepts SecondExchange.odd_k15⟩

/-- Query budgets for the very same 12-bit kernel output being 1.
This does not compare the running times of two explicit TM programs. -/
theorem query_test {ι : Type*} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    (i : ι) (m n d : ℕ) :
    ((∃ R : ExtensionBound.Tree K (Stack.Axes m n), R.depth ≤ d ∧
        Stack.solves K15Code.f R) ↔ 2^(m+n+6) ≤ d) ∧
    ((∃ R : ExtensionBound.Tree K (Stack.Axes m n), R.depth ≤ d ∧
        Stack.sparseSolves K15Code.f R) ↔ (2^m + 7) * (8 * 2^n) ≤ d) :=
  ⟨Stack.algebraic_budget i SecondExchange.odd_k15 m n d,
    Stack.sparse_extension i SecondExchange.odd_k15 m n d⟩

theorem canonical_test (m n s p : ℕ) [Fact (Nat.Prime p)]
    (large : (2^n+1)^64 < p) (bits : p ≤ 2^s) :
    (∀ R : ExtensionBound.Tree (ReadPanel.Single (ZMod p)) (Stack.Axes m n),
      StackRead.Solves K15Code.f R → 2^m ≤ s * R.depth) ∧
    ∃ R : ExtensionBound.Tree (ReadPanel.Single (ZMod p)) (Stack.Axes m n),
      StackRead.Solves K15Code.f R ∧ R.depth ≤ 2^m := by
  have size : Fintype.card (ZMod p) ≤ 2^s := by rwa [ZMod.card]
  exact ⟨StackLinear.single_field size SecondExchange.odd_k15,
    StackRead.upper m n large K15Code.f⟩

/-- Two distinct quantifiers: infinitely many real inputs at one level
versus at least one real input at each level. -/
theorem remaining :
    (Board.language 2).Infinite ∧
    ((∀ k, (Board.language k).Nonempty) ↔ P ≠ NP) ∧
    (P = NP → ∃ K, ∀ k ≥ K, Board.language k = ∅) :=
  ⟨RealBoards.infinitely_many,Board.survival,Board.cutoff⟩
end
end BarrierRoundTrip.ThreeBarriers

#print axioms BarrierRoundTrip.ThreeBarriers.same_tag
#print axioms BarrierRoundTrip.ThreeBarriers.same_fold
#print axioms BarrierRoundTrip.ThreeBarriers.explicit_level
#print axioms BarrierRoundTrip.ThreeBarriers.public_round_trip
#print axioms BarrierRoundTrip.ThreeBarriers.forbidden_export
#print axioms BarrierRoundTrip.ThreeBarriers.proposed_exit
#print axioms BarrierRoundTrip.ThreeBarriers.natural_test
#print axioms BarrierRoundTrip.ThreeBarriers.query_test
#print axioms BarrierRoundTrip.ThreeBarriers.canonical_test
#print axioms BarrierRoundTrip.ThreeBarriers.remaining
