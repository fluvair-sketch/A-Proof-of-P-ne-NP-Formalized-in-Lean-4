import PNP.Determinant
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# A determinant bound with a separate dyadic denominator for each matrix

A row chosen from `C i` needs a factor of `2^(q + b i)` to enter the
same lattice as a row of `G`. In a nonzero term of the determinant expansion,
at most `(C i).rank` rows can incur this cost.
-/

namespace PNP.WeightedDet

noncomputable section

section

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

private def source (C : α → Matrix ι ι ℝ) (G : Matrix ι ι ℝ) : Option α → Matrix ι ι ℝ
  | none => G
  | some i => C i

private def mixed (C : α → Matrix ι ι ℝ) (G : Matrix ι ι ℝ) (f : ι → Option α) :
    Matrix ι ι ℝ :=
  Matrix.of fun r j => source C G (f r) r j

private def weight (q : ℕ) (b : α → ℕ) : Option α → ℕ
  | none => 0
  | some i => q + b i

/-- Transpose the Leibniz formula so that the product index is the row. -/
private theorem det_by_rows (M : Matrix ι ι ℝ) :
    M.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, M r (σ r) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using Matrix.det_apply' M.transpose

private theorem det_eq_sum_mixed [Fintype α] (C : α → Matrix ι ι ℝ) (G : Matrix ι ι ℝ) :
    ((∑ i, C i) + G).det = ∑ f : ι → Option α, (mixed C G f).det := by
  have hsum : (∑ i, C i) + G = ∑ a, source C G a := by
    rw [Fintype.sum_option]
    exact add_comm _ _
  rw [hsum]
  simp only [det_by_rows, mixed, Matrix.of_apply, Matrix.sum_apply]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : ι => Option α) (fun r a => source C G a r (σ r)),
    Finset.mul_sum]

/-- Count each fiber of the row selection using the rank of its own source. -/
private theorem weight_le [Fintype α] (q : ℕ) (b : α → ℕ)
    (C : α → Matrix ι ι ℝ) (G : Matrix ι ι ℝ) (f : ι → Option α)
    (hne : (mixed C G f).det ≠ 0) :
    (∑ r, weight q b (f r)) ≤ ∑ i, (q + b i) * (C i).rank := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ f (weight q b), Fintype.sum_option]
  simp only [weight, Finset.sum_const_zero, zero_add]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  refine Nat.mul_le_mul_left _ ?_
  refine PNP.Determinant.card_le_rank_of_rows_eq (C i) (mixed C G f) _ ?_ hne
  intro r hr j
  simp only [mixed, Matrix.of_apply, (Finset.mem_filter.mp hr).2, source]

/-- Clearing the denominators row by row leaves a factor of `2^q` in every row.
The remaining integer is the determinant of the resulting integer matrix. -/
private theorem mixed_scaled (q : ℕ) (b : α → ℕ) (C : α → Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (f : ι → Option α)
    (hC : ∀ i, PNP.Determinant.Dyadic (b i) (C i))
    (hG : PNP.Determinant.Divisible q G) :
    ∃ z : ℤ, (2 : ℝ) ^ (∑ r, weight q b (f r)) * (mixed C G f).det =
      (2 : ℝ) ^ (q * Fintype.card ι) * (z : ℝ) := by
  have hentry : ∀ r j, ∃ z : ℤ, (2 : ℝ) ^ weight q b (f r) * mixed C G f r j =
      (2 : ℝ) ^ q * (z : ℝ) := by
    intro r j
    cases hr : f r with
    | none =>
      simpa only [weight, pow_zero, one_mul, mixed, Matrix.of_apply, hr, source] using hG r j
    | some i =>
      obtain ⟨z, hz⟩ := hC i r j
      refine ⟨z, ?_⟩
      simp only [weight, pow_add, mul_assoc, mixed, Matrix.of_apply, hr, source, hz]
  choose z hz using hentry
  let Z : Matrix ι ι ℤ := Matrix.of z
  have hmat : Matrix.of (fun r j => (2 : ℝ) ^ weight q b (f r) * mixed C G f r j) =
      (2 : ℝ) ^ q • Z.map (fun x => (x : ℝ)) := by
    ext r j
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    exact hz r j
  refine ⟨Z.det, ?_⟩
  rw [← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_column, hmat, Matrix.det_smul,
    pow_mul, Int.cast_det]

private theorem mixed_even [Fintype α] (q : ℕ) (b : α → ℕ) (C : α → Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (f : ι → Option α)
    (hC : ∀ i, PNP.Determinant.Dyadic (b i) (C i))
    (hG : PNP.Determinant.Divisible q G)
    (hbudget : (∑ i, (q + b i) * (C i).rank) < q * Fintype.card ι) :
    ∃ z : ℤ, (mixed C G f).det = 2 * (z : ℝ) := by
  by_cases hzero : (mixed C G f).det = 0
  · exact ⟨0, by simp [hzero]⟩
  have he : (∑ r, weight q b (f r)) + 1 ≤ q * Fintype.card ι :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (weight_le q b C G f hzero) hbudget)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨z, hz⟩ := mixed_scaled q b C G f hC hG
  refine ⟨(2 : ℤ) ^ t * z, ?_⟩
  apply mul_left_cancel₀ (show (2 : ℝ) ^ (∑ r, weight q b (f r)) ≠ 0 by positivity)
  rw [hz, ht, pow_add, pow_add, pow_one, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

end

/-- Each summand pays for its actual real rank at its own dyadic height. -/
theorem bound {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : ℕ) (b : α → ℕ) (C : α → Matrix ι ι ℝ) (G L : Matrix ι ι ℝ)
    (hC : ∀ i, PNP.Determinant.Dyadic (b i) (C i))
    (hG : PNP.Determinant.Divisible q G)
    (hdecomp : (1 : Matrix ι ι ℝ) = (∑ i, C i) + G + L)
    (hpos : 0 < |(1 - L).det|) (hsmall : |(1 - L).det| < 2) :
    q * Fintype.card ι ≤ ∑ i, (q + b i) * (C i).rank := by
  by_contra h
  have hbudget := lt_of_not_ge h
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (1 - L).det = 2 * (z : ℝ) := by
    choose z hz using fun f => mixed_even q b C G f hC hG hbudget
    have heq : (1 : Matrix ι ι ℝ) - L = (∑ i, C i) + G := sub_eq_iff_eq_add.mpr hdecomp
    refine ⟨∑ f, z f, ?_⟩
    rw [heq, det_eq_sum_mixed, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => hz f
  have hn : z ≠ 0 := by
    intro hzero
    simp [hz, hzero] at hpos
  have hp : 0 < |z| := abs_pos.mpr hn
  have h1 : (1 : ℤ) ≤ |z| := by omega
  have hreal : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast h1
  rw [hz, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsmall
  linarith

end

end PNP.WeightedDet
