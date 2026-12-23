import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import PNP.Determinant

/-!
# A determinant window from entrywise error bounds

The product of the absolute row sums bounds a determinant: after taking
absolute values, the permutations in the Leibniz formula can be enlarged to
all functions. In the row expansion of `det (1 - L)`, the empty subset gives
exactly `1`. Bounding only the remaining terms controls the deviation from `1`
and hence gives both sides of the window needed by `PNP.Determinant`.
-/

namespace PNP.Analytic

noncomputable section

open PNP.Determinant

private theorem prod_one_add_le {α : Type*} [DecidableEq α] (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (s : Finset α) (hs : ∑ i ∈ s, w i ≤ 1 / 2) :
    ∏ i ∈ s, (1 + w i) ≤ 1 + 2 * ∑ i ∈ s, w i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hs
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hs' : ∑ j ∈ s, w j ≤ 1 / 2 := by linarith only [hs, hw i]
    have hu : 1 + 2 * ∑ j ∈ s, w j ≤ 2 := by linarith only [hs']
    calc
      _ ≤ (1 + w i) * (1 + 2 * ∑ j ∈ s, w j) :=
        mul_le_mul_of_nonneg_left (ih hs') (add_nonneg zero_le_one (hw i))
      _ ≤ _ := by
        rw [add_mul, one_mul]
        linarith only [mul_le_mul_of_nonneg_left hu (hw i)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Taking one entry from each row, with or without distinct columns. -/
theorem abs_det_le_row_prod (A : Matrix ι ι ℝ) :
    |A.det| ≤ ∏ i, ∑ j, |A i j| := by
  let e : Equiv.Perm ι ↪ (ι → ι) := ⟨fun σ => σ, Equiv.coe_fn_injective⟩
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod, Matrix.transpose_apply]
  calc
    _ = ∑ f ∈ Finset.univ.map e, ∏ i, |A i (f i)| :=
      (Finset.sum_map Finset.univ e (fun f => ∏ i, |A i (f i)|)).symm
    _ ≤ ∑ f : ι → ι, ∏ i, |A i (f i)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = _ := (Fintype.prod_sum (κ := fun _ : ι => ι) (fun i j => |A i j|)).symm

private theorem abs_det_mixed_le (L : Matrix ι ι ℝ) (s : Finset ι) :
    |(mixed (-L) 1 s).det| ≤ ∏ i ∈ s, ∑ j, |L i j| := by
  refine (abs_det_le_row_prod _).trans_eq ?_
  rw [← Fintype.prod_ite_mem s (fun i => ∑ j, |L i j|)]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [mixed_apply, hi]
  · simp [mixed_apply, hi, Matrix.one_apply, abs_ite]

/-- The identity term cancels on both sides of the row expansion. -/
theorem abs_det_sub_one_le (L : Matrix ι ι ℝ) :
    |(1 - L).det - 1| ≤ (∏ i, (1 + ∑ j, |L i j|)) - 1 := by
  let r : ι → ℝ := fun i => ∑ j, |L i j|
  let d : Finset ι → ℝ := fun s => (mixed (-L) 1 s).det
  have hd : (1 - L).det = ∑ s, d s := by
    rw [sub_eq_neg_add]
    exact det_add_eq_sum_mixed (-L) 1
  have hd0 : d ∅ = 1 := by
    have h : mixed (-L) 1 ∅ = 1 := by
      ext i j
      simp [mixed_apply]
    dsimp only [d]
    rw [h, Matrix.det_one]
  have hp : (∏ i, (1 + ∑ j, |L i j|)) = ∑ s : Finset ι, ∏ i ∈ s, r i :=
    Finset.prod_one_add (f := r) Finset.univ
  let t := (Finset.univ : Finset (Finset ι)).erase ∅
  calc
    _ = |∑ s ∈ t, d s| := by
      dsimp only [t]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hd, hd0]
    _ ≤ ∑ s ∈ t, |d s| := Finset.abs_sum_le_sum_abs d t
    _ ≤ ∑ s ∈ t, ∏ i ∈ s, r i := Finset.sum_le_sum fun s _ => abs_det_mixed_le L s
    _ = _ := by
      dsimp only [t]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hp, Finset.prod_empty]

/-- A nonuniform error budget suffices, even for the empty matrix. -/
theorem det_window_of_sum_lt_half (L : Matrix ι ι ℝ)
    (hs : ∑ i, ∑ j, |L i j| < 1 / 2) :
    0 < |(1 - L).det| ∧ |(1 - L).det| < 2 := by
  have hp := prod_one_add_le (fun i => ∑ j, |L i j|)
    (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) Finset.univ hs.le
  have hd : |(1 - L).det - 1| < 1 :=
    (abs_det_sub_one_le L).trans_lt (by linarith only [hp, hs])
  obtain ⟨hl, hu⟩ := abs_lt.mp hd
  have hpos : 0 < (1 - L).det := by linarith only [hl]
  rw [abs_of_pos hpos]
  exact ⟨hpos, by linarith only [hu]⟩

/-- Entrywise precision at the inverse-square scale gives the determinant window. -/
theorem det_window (L : Matrix ι ι ℝ) {ε : ℝ} (hL : ∀ i j, |L i j| ≤ ε)
    (hε : (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1 / 4) :
    0 < |(1 - L).det| ∧ |(1 - L).det| < 2 := by
  apply det_window_of_sum_lt_half
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, ε :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hL i j
    _ = (Fintype.card ι : ℝ) ^ 2 * ε := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ 1 / 4 := hε
    _ < 1 / 2 := by norm_num

variable {q b : ℕ} {ε : ℝ}

/-- The rank bound with the determinant hypotheses discharged by entrywise precision. -/
theorem rank_height_of_decomposition (C G L : Matrix ι ι ℝ)
    (hC : Dyadic b C) (hG : Divisible q G)
    (hdecomp : (1 : Matrix ι ι ℝ) = C + G + L)
    (hL : ∀ i j, |L i j| ≤ ε) (hε : (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1 / 4) :
    q * Fintype.card ι ≤ (q + b) * C.rank := by
  obtain ⟨hp, hs⟩ := det_window L hL hε
  exact PNP.Determinant.rank_height_of_decomposition C G L hC hG hdecomp hp hs

/-- The same bound for a finite sum, charging each summand its actual rank. -/
theorem rank_height_sum_of_decomposition {α : Type*} [Fintype α]
    (C : α → Matrix ι ι ℝ) (G L : Matrix ι ι ℝ)
    (hC : ∀ a, Dyadic b (C a)) (hG : Divisible q G)
    (hdecomp : (1 : Matrix ι ι ℝ) = (∑ a, C a) + G + L)
    (hL : ∀ i j, |L i j| ≤ ε) (hε : (Fintype.card ι : ℝ) ^ 2 * ε ≤ 1 / 4) :
    q * Fintype.card ι ≤ (q + b) * ∑ a, (C a).rank := by
  obtain ⟨hp, hs⟩ := det_window L hL hε
  exact PNP.Determinant.rank_height_sum_of_decomposition C G L hC hG hdecomp hp hs

end

end PNP.Analytic
