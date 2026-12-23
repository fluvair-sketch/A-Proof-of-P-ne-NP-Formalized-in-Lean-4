import SpanDefect

/-! # A necessary energy bound for each nonzero witness -/

namespace WitnessBound
open GateSelf WalshCube TraceSum FiberEnergy SpanDefect
open scoped Classical
noncomputable section

variable {r : ℕ} {Y : Type}

/-- On a fiber, complete the square against the constant value of `Z`. -/
private theorem fiber_bound (W : Vec r → Y) (u : Vec r) (Z : Vec r → ℚ)
    (c : ConstantOn W Z) (k : ℚ) (y : Y) (hy : y ∈ classes W) :
    (∑ v ∈ fiber W y, (2 * k * (chi u v * Z v) - (Z v) ^ 2)) ≤
      k ^ 2 * ((∑ v ∈ fiber W y, chi u v) ^ 2 / ((fiber W y).card : ℚ)) := by
  obtain ⟨w, hw⟩ := occupied W hy
  have pos : 0 < ((fiber W y).card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, hw⟩)
  have bound (a b n : ℚ) (hn : 0 < n) :
      2 * k * (a * b) - n * b ^ 2 ≤ k ^ 2 * (a ^ 2 / n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn]
    nlinarith only [sq_nonneg (k * a - n * b)]
  calc
    _ = ∑ v ∈ fiber W y, (2 * k * (chi u v * Z w) - (Z w) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro v hv
      have e : W v = W w :=
        (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
      rw [c v w e]
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul]
      exact bound _ _ _ pos

private theorem correlation_bound (W : Vec r → Y) (u : Vec r) (Z : Vec r → ℚ)
    (c : ConstantOn W Z) (k : ℚ) :
    2 * k * ((∑ v, chi u v * Z v) / volume r) - (∑ v, (Z v) ^ 2) / volume r ≤
      k ^ 2 * energy W u := by
  have h := Finset.sum_le_sum (s := classes W) (fiber_bound W u Z c k)
  rw [by_fiber W (fun v => 2 * k * (chi u v * Z v) - (Z v) ^ 2),
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have h' := div_le_div_of_nonneg_right h (volpos r).le
  rw [sub_div, mul_div_assoc, mul_div_assoc] at h'
  exact h'

/-- If the common kernel is readable, every nonzero generator must retain
at least the reciprocal of the number of nonzero indices in the span. -/
theorem necessary (W : Vec r → Y) (A : Finset (Vec r)) (u : Vec r) (hu : u ∈ A)
    (hn : u ≠ 0) (c : ConstantOn W (shadow A)) :
    1 ≤ ((Fintype.card (Submodule.span F (A : Set (Vec r))) : ℚ) - 1) * energy W u := by
  let S := Submodule.span F (A : Set (Vec r))
  let T : Finset S := Finset.univ.erase 0
  let t : S := ⟨u, Submodule.subset_span hu⟩
  have ht : t ∈ T := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    exact hn (congrArg (fun a : S => a.val) h)
  let Z : Vec r → ℚ := fun v => ∑ a ∈ T, chi a.val v
  have erase (v : Vec r) : Z v = shadow A v - 1 := by
    unfold Z T
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : S))]
    change shadow A v - chi 0 v = _
    rw [zero_char]
  have cz : ConstantOn W Z := by
    intro v w he
    rw [erase, erase, c v w he]
  have corr : (∑ v, chi u v * Z v) / volume r = 1 := by
    unfold Z
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem t ht]
    · change (∑ v, chi u v * chi u v) / volume r = 1
      rw [row_orth, ite_eq_left rfl, div_self (volpos r).ne']
    · intro a _ ha
      have hne : u ≠ a.val := fun e => ha (Subtype.ext e.symm)
      rw [row_orth, ite_eq_right hne]
  have norm : (∑ v, (Z v) ^ 2) / volume r = (T.card : ℚ) := sum_norm S T
  have h := correlation_bound W u Z cz (T.card : ℚ)
  rw [corr, norm] at h
  have pos : 0 < (T.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, ht⟩)
  have card : (T.card : ℚ) = (Fintype.card S : ℚ) - 1 := by
    unfold T
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : S)), Finset.card_univ,
      Nat.cast_sub (show 1 ≤ Fintype.card S from Fintype.card_pos), Nat.cast_one]
  change 1 ≤ ((Fintype.card S : ℚ) - 1) * energy W u
  rw [← card]
  by_contra hnot
  have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hnot) pos
  nlinarith only [h, hlt]

end
end WitnessBound
