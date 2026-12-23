import MovingFrame

namespace CrossBound

open scoped Classical

/-- A signed rectangle bound for a matrix with orthogonal rows. -/
theorem square {U V : Type} [Fintype U] [Fintype V] (H : U → V → ℚ)
    (ort : ∀ x y, (∑ v, H x v * H y v) = if x = y then (Fintype.card V : ℚ) else 0)
    (A : Finset U) (B : Finset V) (f : U → ℚ) (g : V → ℚ)
    (hf : ∀ x, f x * f x = 1) (hg : ∀ y, g y * g y = 1) :
    (∑ x ∈ A, ∑ y ∈ B, H x y * f x * g y) ^ 2 ≤
      (A.card : ℚ) * B.card * Fintype.card V := by
  have signed_ort (x z : U) :
      (∑ v, H x v * f x * (H z v * f z)) =
        if x = z then (Fintype.card V : ℚ) else 0 := by
    calc
      _ = (∑ v, H x v * H z v) * (f x * f z) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => mul_mul_mul_comm (H x v) (f x) (H z v) (f z)
      _ = _ := by
        rw [ort]
        by_cases h : x = z <;> simp [h, hf]
  let t (v : V) := ∑ x ∈ A, H x v * f x
  -- Over all columns, only diagonal pairs of rows contribute to the energy.
  have energy : (∑ v, t v ^ 2) = (A.card : ℚ) * Fintype.card V := by
    simp only [t, pow_two, Finset.sum_mul_sum]
    rw [← Finset.sum_comm_cycle]
    simp_rw [signed_ort]
    rw [← nsmul_eq_mul]
    apply Finset.sum_eq_card_nsmul
    intro x hx
    exact Finset.sum_ite_eq_of_mem A x (fun _ => (Fintype.card V : ℚ)) hx
  have hsub : (∑ y ∈ B, t y ^ 2) ≤ ∑ y, t y ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg (t y)
  have hsign : (∑ y ∈ B, g y ^ 2) = (B.card : ℚ) := by
    simp only [pow_two, hg, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc
    _ = (∑ y ∈ B, t y * g y) ^ 2 := by
      rw [Finset.sum_comm]
      simp only [t, Finset.sum_mul]
    _ ≤ (∑ y ∈ B, t y ^ 2) * (∑ y ∈ B, g y ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq B t g
    _ ≤ (∑ y, t y ^ 2) * (B.card : ℚ) := by
      rw [hsign]
      exact mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg _)
    _ = _ := by rw [energy, mul_right_comm]

end CrossBound
