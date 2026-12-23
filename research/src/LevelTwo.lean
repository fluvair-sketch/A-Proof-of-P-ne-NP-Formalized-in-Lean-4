import FixedHardness
import MixedNP
import PivotFamily
import MixedMaskBoard
import ResidueLift

/-! Complexity of the original fixed-level board language. For sufficiently
long formula encodings one positive and one negative extension suffice.
The finite initial segment can be handled in P. This is an NP membership
proof, not a practical exhaustive algorithm or a separation theorem. -/
namespace BarrierRoundTrip.LevelTwo
open Complexity LivePairs FixedTests
open SecondExchange (Square Panel)
open Mixed (mixed core)

theorem build (q : Query) (large : 16384 ≤ q.1.length) (both : mixed q) :
    ∃ A : Panel 7, Square 2 q A := by
  obtain ⟨v,make⟩ := Mixed.families both
  obtain ⟨d,start,stop,safe⟩ :=
    Residue.window (2*q.1.length+q.2.length+12) v (core q+6144)
  have fits : d ≤ q.1.length+1 := by unfold core at stop; omega
  obtain ⟨a,h⟩ := make d start fits
  exact Mixed.board_of_depth h safe

theorem whole {k : ℕ} (hk : k ≤ 2) (q : Query) (large : 16384 ≤ q.1.length) (both : mixed q) :
    ∃ A : Panel 7, Square k q A := by
  obtain ⟨A,sq⟩ := build q large both
  exact ⟨A,SecondExchange.weaken hk sq⟩

theorem large_iff {k : ℕ} (hk : k ≤ 2) (q : Query) (large : 16384 ≤ q.1.length) :
    packed q ∈ Board.language k ↔ mixed q := by
  rw [Board.packed_iff]
  exact ⟨fun ⟨_,a⟩ => Mixed.need a,whole hk q large⟩

theorem lower_levels {k : ℕ} (hk : k ≤ 2) : NPComplete (Board.language k) :=
  ⟨Mixed.np_of_threshold (whole hk),Lift.hard hk⟩

theorem complete : NPComplete (Board.language 2) := lower_levels le_rfl

/-- The two-quantifier verifier of this *particular* language can be
replaced by one existential block, without a class collapse assumption. -/
theorem one_block :
    polyExistsLang Board.outer (polyForallLang Board.inner (Board.check 2)) =
      polyExistsLang Mixed.bound (Mixed.verifier 2 16384) ∧
    Mixed.verifier 2 16384 ∈ P := by
  rw [← Board.stack, Mixed.one_block build]
  exact ⟨rfl,Mixed.verifier_P _ _⟩

theorem second_hard_iff :
    (∀ L ∈ SigmaP 2, L ≤ₚ Board.language 2) ↔ SigmaP 2 = NP := by
  constructor
  · intro all
    refine Set.Subset.antisymm ?_ ?_
    · intro L h
      obtain ⟨f,fp,red⟩ := all L h
      have eq : L = f ⁻¹' Board.language 2 := Set.ext red
      rw [eq]
      exact mem_NP_preimage fp complete.1
    · rw [← sigma_one]
      exact SigmaP_subset_SigmaP_succ 1
  · intro equal
    rw [equal]
    exact complete.2

end BarrierRoundTrip.LevelTwo

#print axioms BarrierRoundTrip.LevelTwo.build
#print axioms BarrierRoundTrip.LevelTwo.large_iff
#print axioms BarrierRoundTrip.LevelTwo.complete
#print axioms BarrierRoundTrip.LevelTwo.one_block
#print axioms BarrierRoundTrip.LevelTwo.second_hard_iff
