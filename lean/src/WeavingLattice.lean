import PNP.Replay
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Equality in the weighted bound

The private row expansion through mixed_scaled is reproduced from
PNP.WeightedDet so that its original API and every existing proof stay
unchanged. The non-strict lattice and adjugate conclusions below are new
to this manuscript. No supply or class separation is assumed.
-/
namespace WeavingPaper.Lattice
open PNP.Determinant
noncomputable section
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


variable [Fintype α]

private theorem term_int (q : ℕ) (b : α → ℕ)
    (C : α → Matrix ι ι ℝ) (G : Matrix ι ι ℝ)
    (hC : ∀ i, Dyadic (b i) (C i)) (hG : Divisible q G)
    (cap : ∑ i, (q+b i) * (C i).rank ≤ q * Fintype.card ι)
    (f : ι → Option α) : ∃ z : ℤ, (mixed C G f).det = (z : ℝ) := by
  by_cases h : (mixed C G f).det = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨t, eq⟩ := Nat.exists_eq_add_of_le ((weight_le q b C G f h).trans cap)
  obtain ⟨z, hz⟩ := mixed_scaled q b C G f hC hG
  refine ⟨(2 : ℤ)^t*z, ?_⟩
  apply mul_left_cancel₀ (show (2 : ℝ)^(∑ r, weight q b (f r)) ≠ 0 by positivity)
  rw [hz, eq, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc]

theorem integral {q : ℕ} {b : α → ℕ} {C : α → Matrix ι ι ℝ}
    (hC : ∀ i, Dyadic (b i) (C i))
    (cap : ∑ i, (q+b i) * (C i).rank ≤ q * Fintype.card ι)
    {G : Matrix ι ι ℝ} (hG : Divisible q G) :
    ∃ z : ℤ, ((∑ i, C i)+G).det = (z : ℝ) := by
  choose z hz using term_int q b C G hC hG cap
  refine ⟨∑ f, z f, ?_⟩
  rw [det_eq_sum_mixed, Int.cast_sum]
  exact Finset.sum_congr rfl fun f _ => hz f

/-- Perturb a free lattice row by a single basis vector times 2^q. -/
theorem cofactor {q : ℕ} {b : α → ℕ} {C : α → Matrix ι ι ℝ}
    (hC : ∀ i, Dyadic (b i) (C i))
    (cap : ∑ i, (q+b i) * (C i).rank ≤ q * Fintype.card ι)
    {G : Matrix ι ι ℝ} (hG : Divisible q G) :
    Dyadic q ((∑ i, C i)+G).adjugate := by
  intro i j
  let A := (∑ i, C i)+G
  let v : ι → ℝ := (2:ℝ)^q • Pi.single i 1
  let H := G.updateRow j (G j+v)
  have lattice : Divisible q H := by
    intro r c
    by_cases h : r=j
    · subst r
      obtain ⟨z,hz⟩ := hG j c
      by_cases e : c=i
      · subst c
        refine ⟨z+1, ?_⟩
        simp [H, v, hz, mul_add]
      refine ⟨z, ?_⟩
      simp [H, v, Pi.single_eq_of_ne e, hz]
    simpa only [H, Matrix.updateRow_ne h] using hG r c
  have eq : (∑ i, C i)+H = A.updateRow j (A j+v) := by
    ext r c
    by_cases h : r=j
    · subst r
      simp [H,A,add_assoc]
    simp [H,A,Matrix.updateRow_ne h]
  obtain ⟨x,hx⟩ := integral hC cap lattice
  obtain ⟨y,hy⟩ := integral hC cap hG
  rw [eq, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, show A.det=(y:ℝ) from hy] at hx
  unfold v at hx
  rw [Matrix.det_updateRow_smul] at hx
  refine ⟨x-y, ?_⟩
  change (2:ℝ)^q * A.adjugate i j = _
  rw [Matrix.adjugate_apply, Int.cast_sub]
  linarith

end
end WeavingPaper.Lattice
