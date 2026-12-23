import TraceSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open GateSelf WalshCube TraceSum

namespace LossBound

open scoped Classical

noncomputable section

variable {r : ℕ} {Y : Type}

/-- Fraction of inputs on which the decoder predicts the wrong parity. -/
def loss (W : Vec r → Y) (u : Vec r) (d : Y → Bool) : ℚ :=
  (∑ v, if (d (W v) = true ↔ dot u v ≠ 0) then (0 : ℚ) else 1) /
    (Fintype.card (Vec r) : ℚ)

private def bitSign (b : Bool) : ℚ := if b then -1 else 1

private lemma bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

/-- The decoder sign is constant on each fiber. -/
private lemma signed_bias (W : Vec r → Y) (u : Vec r) (d : Y → Bool) :
    1 - 2 * loss W u d =
      (∑ y ∈ classes W, bitSign (d y) * ∑ v ∈ fiber W y, chi u v) /
        (Fintype.card (Vec r) : ℚ) := by
  have hN : (Fintype.card (Vec r) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ y ∈ classes W, bitSign (d y) * ∑ v ∈ fiber W y, chi u v) =
      ∑ v, bitSign (d (W v)) * chi u v := by
    rw [← by_fiber W (fun v => bitSign (d (W v)) * chi u v)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hw : W v = y := by simpa [fiber] using hv
    rw [hw]
  have hpoint (v : Vec r) : bitSign (d (W v)) * chi u v =
      1 - 2 * (if (d (W v) = true ↔ dot u v ≠ 0) then (0 : ℚ) else 1) := by
    cases d (W v) <;> by_cases h : dot u v = 0 <;> norm_num [bitSign, chi, h]
  rw [loss, hsum]
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, sub_div, div_self hN, mul_div_assoc]

/-- Weighted Cauchy-Schwarz with fiber sizes as weights, entirely over the rationals. -/
private lemma bias_sq_le_energy (W : Vec r → Y) (u : Vec r) (d : Y → Bool) :
    (1 - 2 * loss W u d) ^ 2 ≤ energy W u := by
  have hcard : (∑ y ∈ classes W, ((fiber W y).card : ℚ)) =
      (Fintype.card (Vec r) : ℚ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      by_fiber W (fun _ => (1 : ℚ))
  have hpos : ∀ y ∈ classes W, 0 < ((fiber W y).card : ℚ) := by
    intro y hy
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr (occupied W hy))
  have h := Finset.sq_sum_div_le_sum_sq_div (classes W)
    (fun y => bitSign (d y) * ∑ v ∈ fiber W y, chi u v) hpos
  rw [hcard] at h
  simp only [mul_pow, bitSign_sq, one_mul] at h
  rw [signed_bias, div_pow, pow_two (Fintype.card (Vec r) : ℚ), ← div_div, energy]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

/-- Low energy forces any two decoders to have large combined loss. -/
theorem two (W : Vec r → Y) (u : Vec r) (f g : Y → Bool) (eps : ℚ)
    (pos : 0 ≤ eps) (low : energy W u ≤ eps ^ 2) :
    1 - eps ≤ loss W u f + loss W u g := by
  have bound (d : Y → Bool) : 1 - 2 * loss W u d ≤ eps :=
    le_of_sq_le_sq ((bias_sq_le_energy W u d).trans low) pos
  linarith only [bound f, bound g]

end

end LossBound
