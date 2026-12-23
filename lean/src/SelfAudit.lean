import Mathlib.Data.ZMod.Basic
import PNP.Replay

/-!
# A finite separation test for a single gate

`X` indexes the actual inputs on which flipping the gate invalidates the result.
The columns `f j` give the constant, original inputs and earlier gates on `X`;
`g` gives the gate under audit. Including the constant column makes a linear
combination of the columns an affine replacement.
-/

namespace SelfAudit

variable {X J : Type} [Fintype X]

private theorem bit_one {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  apply (ZMod.val_eq_one (by decide : 1 < 2) z).mp
  exact Nat.le_antisymm (Nat.le_of_lt_succ (ZMod.val_lt z)) (ZMod.val_pos.mpr hz)

/-- Eliminate the columns one at a time, keeping the test on the original rows. -/
private theorem separate_on (f : J → X → ZMod 2) (s : Finset J) (g : X → ZMod 2)
    (h : ¬ ∃ a : J → ZMod 2, ∑ j ∈ s, a j • f j = g) :
    ∃ t : X → ZMod 2, (∀ j ∈ s, t ⬝ᵥ f j = 0) ∧ t ⬝ᵥ g = 1 := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty =>
      have hg : g ≠ 0 := fun e => h ⟨0, by rw [Finset.sum_empty, e]⟩
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hg
      refine ⟨Pi.single x 1, fun j hj => (Finset.notMem_empty j hj).elim, ?_⟩
      rw [single_one_dotProduct]
      exact bit_one hx
  | insert i s hi ih =>
      -- Fixing the coefficient at i leaves an unrepresentable residual on s.
      have residual (b : ZMod 2) :
          ¬ ∃ a : J → ZMod 2, ∑ j ∈ s, a j • f j = g - b • f i := by
        rintro ⟨a, ha⟩
        refine h ⟨Function.update a i b, ?_⟩
        have old : (∑ j ∈ s, Function.update a i b j • f j) = ∑ j ∈ s, a j • f j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          rw [Function.update_of_ne hji]
        rw [Finset.sum_insert hi, Function.update_self, old, ha, add_comm, sub_add_cancel]
      obtain ⟨t, ht, htg⟩ := ih g (by simpa only [zero_smul, sub_zero] using residual 0)
      by_cases hti : t ⬝ᵥ f i = 0
      · refine ⟨t, ?_, htg⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hti
        · exact ht j hj
      -- Now t takes value one on both g and f i. Correct the test for g - f i
      -- by a multiple of t to kill f i without changing its value on g - f i.
      have hp := bit_one hti
      obtain ⟨u, hu, hug⟩ := ih (g - f i) (by simpa only [one_smul] using residual 1)
      rw [dotProduct_sub] at hug
      refine ⟨u - (u ⬝ᵥ f i) • t, ?_, ?_⟩
      · intro j hj
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hp, mul_one, sub_self]
        · rw [hu j hj, ht j hj, mul_zero, sub_zero]
      · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, htg, mul_one]
        exact hug

/-- A gate has no affine replacement on the critical inputs exactly when some
parity test on those inputs kills every available column but not the gate. -/
theorem no_replacement_iff_exists_test [Fintype J] (f : J → X → ZMod 2) (g : X → ZMod 2) :
    (¬ ∃ a : J → ZMod 2, ∀ x, ∑ j, a j * f j x = g x) ↔
      ∃ test : X → ZMod 2, (∀ j, ∑ x, test x * f j x = 0) ∧ ∑ x, test x * g x = 1 := by
  have rep (a : J → ZMod 2) : (∑ j, a j • f j) = g ↔ ∀ x, ∑ j, a j * f j x = g x := by
    rw [funext_iff]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h
    have h' : ¬ ∃ a : J → ZMod 2, ∑ j, a j • f j = g := by
      rintro ⟨a, ha⟩
      exact h ⟨a, (rep a).mp ha⟩
    obtain ⟨t, ht, htg⟩ := separate_on f Finset.univ g h'
    exact ⟨t, fun j => ht j (Finset.mem_univ j), htg⟩
  · rintro ⟨t, ht, htg⟩ ⟨a, ha⟩
    change ∀ j, t ⬝ᵥ f j = 0 at ht
    have hzero : t ⬝ᵥ g = 0 := by
      rw [← (rep a).mpr ha, dotProduct_sum]
      simp only [dotProduct_smul, ht, smul_zero, Finset.sum_const_zero]
    exact zero_ne_one (hzero.symm.trans htg)

end SelfAudit
