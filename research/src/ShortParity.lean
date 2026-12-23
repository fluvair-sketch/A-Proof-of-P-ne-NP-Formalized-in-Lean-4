import PNP.Replay
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace ShortParity

private theorem bit_one {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  apply (ZMod.val_eq_one (by decide : 1 < 2) z).mp
  exact Nat.le_antisymm (Nat.le_of_lt_succ (ZMod.val_lt z)) (ZMod.val_pos.mpr hz)

/-- A parity certificate can be restricted to at most one row per column,
including the distinguished column, without adding any new rows. -/
theorem thin {X J : Type} [Fintype X] [Fintype J] (f : J → X → ZMod 2) (g t : X → ZMod 2)
    (hz : ∀ j, ∑ x, t x * f j x = 0) (ho : ∑ x, t x * g x = 1) :
    ∃ s : Finset X, s.card ≤ Fintype.card J + 1 ∧ (∀ x ∈ s, t x ≠ 0) ∧
      (∀ j, ∑ x ∈ s, f j x = 0) ∧ (∑ x ∈ s, g x) = 1 := by
  classical
  let row (x : X) (i : Option J) : ZMod 2 :=
    match i with
    | none => g x
    | some j => f j x
  -- Keep an independent spanning family indexed by original support elements.
  obtain ⟨b, hb, _, hspan, hind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) row) (Set.empty_subset {x | t x ≠ 0})
  have hcard : b.toFinset.card ≤ Fintype.card J + 1 := by
    unfold LinearIndepOn at hind
    rw [Set.toFinset_card]
    simpa only [Module.finrank_pi, Fintype.card_option] using hind.fintype_card_le_finrank
  have hmem : (∑ x, t x • row x) ∈ Submodule.span (ZMod 2) (row '' (b.toFinset : Set X)) := by
    rw [Set.coe_toFinset]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases hx : t x = 0
    · rw [hx, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hspan ⟨x, hx, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (ZMod 2)).mp hmem
  -- Every nonzero coefficient is one, so a subset suffices.
  let s := b.toFinset.filter fun x => c x ≠ 0
  have hsum : (∑ x ∈ s, row x) = ∑ x, t x • row x := by
    refine Eq.trans ?_ hc
    unfold s
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : c x = 0
    · simp [hx]
    · rw [ite_eq_left hx, bit_one hx, one_smul]
  refine ⟨s, (Finset.card_filter_le _ _).trans hcard, ?_, ?_, ?_⟩
  · exact fun x hx => hb (Set.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
  · intro j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row, hz j] using congrFun hsum (some j)
  · simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row, ho] using congrFun hsum none

end ShortParity
