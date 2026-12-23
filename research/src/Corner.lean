import PNP.Replay
import Mathlib.Data.ZMod.Basic

namespace Corner

def flag (u a : ZMod 2) : ZMod 2 := if u = a then 1 else 0

private theorem bit (u : ZMod 2) : u = 0 ∨ u = 1 := by
  by_cases h : u = 0
  · exact Or.inl h
  · right
    apply (ZMod.val_eq_one (by decide : 1 < 2) u).mp
    exact Nat.le_antisymm (Nat.le_of_lt_succ (ZMod.val_lt u)) (ZMod.val_pos.mpr h)

private theorem flag_eq (u a : ZMod 2) : flag u a = u + (1 + a) := by
  rcases bit u with rfl | rfl <;> rcases bit a with rfl | rfl <;> decide

/-- Every pair of bit values occurs an odd number of times. -/
theorem odd {X : Type} (s : Finset X) (L R : X → ZMod 2)
    (h0 : ∑ _x ∈ s, (1 : ZMod 2) = 0) (hl : ∑ x ∈ s, L x = 0)
    (hr : ∑ x ∈ s, R x = 0) (hp : ∑ x ∈ s, L x * R x = 1)
    (a b : ZMod 2) : ∑ x ∈ s, flag (L x) a * flag (R x) b = 1 := by
  have hc (c : ZMod 2) : ∑ _x ∈ s, c = 0 := by
    simpa only [Finset.sum_mul, one_mul, zero_mul] using congrArg (fun t => t * c) h0
  have shift (c d : ZMod 2) : ∑ x ∈ s, (L x + c) * (R x + d) = 1 := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    rw [hp, ← Finset.sum_mul, hl, ← Finset.mul_sum, hr, hc]
    simp
  simp only [flag_eq]
  exact shift (1 + a) (1 + b)

/-- The four distinct pairs in the image require at least four elements. -/
theorem four_le_card {X : Type} (s : Finset X) (L R : X → ZMod 2)
    (h0 : ∑ _x ∈ s, (1 : ZMod 2) = 0) (hl : ∑ x ∈ s, L x = 0)
    (hr : ∑ x ∈ s, R x = 0) (hp : ∑ x ∈ s, L x * R x = 1) : 4 ≤ s.card := by
  let pairs : Finset (ZMod 2 × ZMod 2) := {(0, 0), (0, 1), (1, 0), (1, 1)}
  have hsub : pairs ⊆ s.image (fun x => (L x, R x)) := by
    intro p _
    by_contra h
    have hz : ∑ x ∈ s, flag (L x) p.1 * flag (R x) p.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases hL : L x = p.1
      · have hR : R x ≠ p.2 := fun he =>
          h (Finset.mem_image.mpr ⟨x, hx, Prod.ext hL he⟩)
        simp [flag, hR]
      · simp [flag, hL]
    exact one_ne_zero ((odd s L R h0 hl hr hp p.1 p.2).symm.trans hz)
  calc
    4 = pairs.card := by unfold pairs; decide
    _ ≤ (s.image (fun x => (L x, R x))).card := Finset.card_le_card hsub
    _ ≤ s.card := Finset.card_image_le

end Corner
