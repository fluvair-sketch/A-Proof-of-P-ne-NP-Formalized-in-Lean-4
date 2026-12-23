import Protected

/-! # Pooled least squares on a finite sample

Only attained labels are used in the decomposition, so the label types need
not be finite. The loss is a sum of squares, without normalization.
-/

namespace Pooled
open scoped Classical
noncomputable section

variable {I Y B : Type} [Fintype I]

/-- The sample points carrying label `y`. -/
def cell (W : I → Y) (y : Y) : Finset I :=
  Finset.univ.filter fun i => W i = y

/-- The conditional mean, with value zero on an empty cell. -/
def mean (W : I → Y) (f : I → ℚ) (y : Y) : ℚ :=
  (∑ i ∈ cell W y, f i) / ((cell W y).card : ℚ)

def fit (W : I → Y) (f : I → ℚ) (i : I) : ℚ := mean W f (W i)

def loss (W : I → Y) (f : I → ℚ) : ℚ := ∑ i, (f i - fit W f i)^2

theorem loss_nonneg (W : I → Y) (f : I → ℚ) : 0 ≤ loss W f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem cell_card_ne_zero (W : I → Y) (i : I) :
    ((cell W (W i)).card : ℚ) ≠ 0 := by
  have h : (cell W (W i)).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr h)

/-- Residuals are orthogonal to every function of the observed label. -/
theorem sum_residual (W : I → Y) (f : I → ℚ) (g : Y → ℚ) :
    (∑ i, (f i - fit W f i) * g (W i)) = 0 := by
  let r (i : I) := (f i - fit W f i) * g (W i)
  have grouped : (∑ y ∈ Finset.univ.image W, ∑ i ∈ cell W y, r i) = ∑ i, r i := by
    unfold cell
    exact Finset.sum_fiberwise_of_maps_to (g := W) (fun _ hi => Finset.mem_image_of_mem W hi) r
  change (∑ i, r i) = 0
  rw [← grouped]
  apply Finset.sum_eq_zero
  intro y hy
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
  calc
    _ = ∑ i ∈ cell W (W k), (f i - mean W f (W k)) * g (W k) := by
      apply Finset.sum_congr rfl
      intro i hi
      have e : W i = W k := (Finset.mem_filter.mp hi).2
      unfold r fit
      rw [e]
    _ = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mean, mul_div_cancel₀ _ (cell_card_ne_zero W k), sub_self, zero_mul]

/-- Squared error against any label-based predictor splits into the fitted
loss and the squared distance from the fit. -/
theorem sum_sq_sub (W : I → Y) (f : I → ℚ) (g : Y → ℚ) :
    (∑ i, (f i - g (W i))^2) = loss W f + ∑ i, (fit W f i - g (W i))^2 := by
  have orth : (∑ i, (f i - fit W f i) * (fit W f i - g (W i))) = 0 :=
    sum_residual W f (fun y => mean W f y - g y)
  calc
    _ = (loss W f + ∑ i, (fit W f i - g (W i))^2) +
        2 * (∑ i, (f i - fit W f i) * (fit W f i - g (W i))) := by
      unfold loss
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [orth, mul_zero, add_zero]

/-- Adding a label splits pooled loss into within-cell loss and the squared
change of fitted values, counted once per sample point. -/
theorem split (W : I → Y) (f : I → ℚ) (b : I → B) :
    loss W f = loss (fun i => (b i, W i)) f +
      ∑ i, (fit (fun j => (b j, W j)) f i - fit W f i)^2 :=
  sum_sq_sub (fun i => (b i, W i)) f (fun y => mean W f y.2)

theorem zero_iff (W : I → Y) (f : I → ℚ) :
    loss W f = 0 ↔ ∀ i j, W i = W j → f i = f j := by
  unfold loss
  constructor
  · intro hz
    have balance (i : I) : f i = mean W f (W i) := by
      have e := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (f j - fit W f j))).mp hz i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    intro i j h
    exact (balance i).trans ((congrArg (mean W f) h).trans (balance j).symm)
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    have hc : (∑ j ∈ cell W (W i), f j) = ∑ _ ∈ cell W (W i), f i :=
      Finset.sum_congr rfl (fun j hj => h j i (Finset.mem_filter.mp hj).2)
    rw [fit, mean, hc, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (cell_card_ne_zero W i), sub_self, zero_pow (by decide : 2 ≠ 0)]

theorem pos_iff (W : I → Y) (f : I → ℚ) :
    0 < loss W f ↔ ∃ i j, W i = W j ∧ f i ≠ f j := by
  rw [lt_iff_le_and_ne, and_iff_right (loss_nonneg W f), ne_comm, ne_eq, zero_iff]
  constructor
  · intro h
    by_contra no
    exact h (fun i j he => Classical.byContradiction fun ne => no ⟨i, j, he, ne⟩)
  · rintro ⟨i, j, eq, diff⟩ h
    exact diff (h i j eq)

end
end Pooled
