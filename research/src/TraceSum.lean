import WalshCube
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Walsh energy of a partition of the cube

Only the values attained by `W` are summed over, so its codomain need not be finite.
-/

open GateSelf WalshCube
open scoped Classical

noncomputable section

namespace TraceSum

lemma sum_div_rat {ι : Type} (s : Finset ι) (f : ι → ℚ) (a : ℚ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

variable {r : ℕ} {Y : Type}

/-- The labels of the occupied fibers. -/
def classes (W : Vec r → Y) : Finset Y := Finset.univ.image W

/-- The cube points carrying label `y`. -/
def fiber (W : Vec r → Y) (y : Y) : Finset (Vec r) :=
  Finset.univ.filter fun v => W v = y

/-- The mean square of the fiber averages of the character indexed by `u`. -/
def energy (W : Vec r → Y) (u : Vec r) : ℚ :=
  (∑ y ∈ classes W, (∑ v ∈ fiber W y, chi u v) ^ 2 / ((fiber W y).card : ℚ)) /
    (Fintype.card (Vec r) : ℚ)

theorem occupied (W : Vec r → Y) {y : Y} (hy : y ∈ classes W) :
    (fiber W y).Nonempty := by
  unfold classes at hy
  obtain ⟨v, hv, h⟩ := Finset.mem_image.mp hy
  unfold fiber
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩

theorem by_fiber (W : Vec r → Y) (g : Vec r → ℚ) :
    (∑ y ∈ classes W, ∑ v ∈ fiber W y, g v) = ∑ v, g v := by
  unfold classes fiber
  exact Finset.sum_fiberwise_of_maps_to (g := W) (fun _ hv => Finset.mem_image_of_mem W hv) g

private theorem fiber_size_ne_zero (W : Vec r → Y) {y : Y} (hy : y ∈ classes W) :
    ((fiber W y).card : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (occupied W hy))

private theorem cube_size_ne_zero (r : ℕ) : (Fintype.card (Vec r) : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- After expanding the square, orthogonality leaves only the diagonal pairs in `s`. -/
private theorem square_sum (s : Finset (Vec r)) :
    (∑ u : Vec r, (∑ v ∈ s, chi u v) ^ 2) =
      (s.card : ℚ) * (Fintype.card (Vec r) : ℚ) := by
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [← Finset.sum_comm_cycle]
  simp_rw [WalshCube.orth]
  rw [← nsmul_eq_mul]
  apply Finset.sum_eq_card_nsmul
  intro v hv
  exact Finset.sum_ite_eq_of_mem s v (fun _ => (Fintype.card (Vec r) : ℚ)) hv

/-- Each occupied fiber contributes one unit to the total Walsh energy. -/
theorem total (W : Vec r → Y) : (∑ u, energy W u) = ((classes W).card : ℚ) := by
  unfold energy
  rw [← sum_div_rat, Finset.sum_comm]
  apply (div_eq_iff (cube_size_ne_zero r)).mpr
  rw [← nsmul_eq_mul]
  apply Finset.sum_eq_card_nsmul
  intro y hy
  rw [← sum_div_rat, square_sum, mul_div_cancel_left₀ _ (fiber_size_ne_zero W hy)]

theorem zero_energy (W : Vec r → Y) : energy W 0 = 1 := by
  unfold energy
  apply (div_eq_iff (cube_size_ne_zero r)).mpr
  rw [one_mul]
  calc
    _ = ∑ y ∈ classes W, ∑ _v ∈ fiber W y, (1 : ℚ) := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      simp only [WalshCube.zero_char, Finset.sum_const, nsmul_eq_mul, mul_one, pow_two]
      exact mul_div_cancel_right₀ _ (fiber_size_ne_zero W hy)
    _ = (Fintype.card (Vec r) : ℚ) := by
      rw [by_fiber W (fun _ => 1), Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]

theorem nonzero_sum (W : Vec r → Y) :
    (∑ u ∈ Finset.univ.erase (0 : Vec r), energy W u) = (classes W).card - (1 : ℚ) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Vec r)), total, zero_energy]

/-- Some nonconstant character has energy at most the mean over all nonzero indices. -/
theorem averaging (W : Vec r → Y) (h : 1 < Fintype.card (Vec r)) :
    ∃ u : Vec r, u ≠ 0 ∧ energy W u ≤
      ((classes W).card - (1 : ℚ)) / ((Fintype.card (Vec r) : ℚ) - 1) := by
  have hs : (Finset.univ.erase (0 : Vec r)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ (0 : Vec r)), Finset.card_univ]
    exact Nat.sub_pos_of_lt h
  have hd : 0 < (Fintype.card (Vec r) : ℚ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr h)
  obtain ⟨u, hu, hle⟩ := Finset.exists_le_of_sum_le (f := energy W)
    (g := fun _ => ((classes W).card - (1 : ℚ)) / ((Fintype.card (Vec r) : ℚ) - 1)) hs (by
      apply le_of_eq
      rw [nonzero_sum, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : Vec r)), Finset.card_univ,
        Nat.cast_sub h.le, Nat.cast_one, mul_div_cancel₀ _ hd.ne'])
  exact ⟨u, (Finset.mem_erase.mp hu).1, hle⟩

theorem small (W : Vec r → Y) (h : (classes W).card < Fintype.card (Vec r)) :
    ∃ u : Vec r, u ≠ 0 ∧ energy W u < 1 := by
  have hc : 1 ≤ (classes W).card := by
    apply Finset.one_le_card.mpr
    unfold classes
    exact ⟨W 0, Finset.mem_image_of_mem W (Finset.mem_univ (0 : Vec r))⟩
  have hsize := lt_of_le_of_lt hc h
  obtain ⟨u, hu, hle⟩ := averaging W hsize
  have hd : 0 < (Fintype.card (Vec r) : ℚ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hsize)
  exact ⟨u, hu, hle.trans_lt ((div_lt_one hd).mpr (sub_lt_sub_right (Nat.cast_lt.mpr h) 1))⟩

end TraceSum

end
