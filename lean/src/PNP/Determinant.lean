import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank and dyadic height from a real matrix decomposition

The row expansion, the bound on the number of selected rows, and the integer
witness for each determinant are consequences of the matrices themselves.
The final bridge takes only the analytic window for `det (1 - L)` as a
separate estimate. The dimension need not be a power of two.
-/

namespace PNP.Determinant

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {q b k : ℕ}

/-- Clearing the common denominator makes every entry integral. -/
def Dyadic (b : ℕ) (C : Matrix ι ι ℝ) : Prop :=
  ∀ i j, ∃ z : ℤ, (2 : ℝ) ^ b * C i j = (z : ℝ)

/-- The entries belong to the lattice `2^q ℤ` inside the reals. -/
def Divisible (q : ℕ) (G : Matrix ι ι ℝ) : Prop :=
  ∀ i j, ∃ z : ℤ, G i j = (2 : ℝ) ^ q * (z : ℝ)

/-- Take the rows in `s` from `C` and all other rows from `G`. -/
def mixed (C G : Matrix ι ι ℝ) (s : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of (s.piecewise (fun i => C i) (fun i => G i))

theorem mixed_apply (C G : Matrix ι ι ℝ) (s : Finset ι) (i j : ι) :
    mixed C G s i j = if i ∈ s then C i j else G i j := by
  by_cases hi : i ∈ s <;> simp [mixed, hi]

/-- The actual alternating map on rows supplies the entire expansion. -/
theorem det_add_eq_sum_mixed (C G : Matrix ι ι ℝ) :
    (C + G).det = ∑ s : Finset ι, (mixed C G s).det :=
  (Matrix.detRowAlternating (n := ι) (R := ℝ)).map_add_univ
    (fun i => C i) (fun i => G i)

/-- Any rows shared with an invertible matrix are independent, even if the
remaining rows are arbitrary. In particular their number is at most `C.rank`. -/
theorem card_le_rank_of_rows_eq (C M : Matrix ι ι ℝ) (s : Finset ι)
    (hrows : ∀ i ∈ s, ∀ j, C i j = M i j) (hne : M.det ≠ 0) :
    s.card ≤ C.rank := by
  let e : s → ι := fun i => i.val
  have heq : C.submatrix e id = M.submatrix e id := by
    ext i j
    exact hrows i.val i.property j
  have hi : LinearIndependent ℝ (M.submatrix e id).row :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hne).comp e Subtype.val_injective
  have h := Matrix.rank_submatrix_le C e id
  rw [heq, hi.rank_matrix, Fintype.card_coe] at h
  exact h

theorem mixed_det_eq_zero_of_rank_lt (C G : Matrix ι ι ℝ) (s : Finset ι)
    (h : C.rank < s.card) : (mixed C G s).det = 0 := by
  by_contra hne
  apply h.not_ge
  apply card_le_rank_of_rows_eq C (mixed C G s) s _ hne
  intro i hi j
  rw [mixed_apply, if_pos hi]

/-- After a uniform scaling, a mixed matrix is an integer matrix with a
factor `2^(q+b)` on each of the rows outside `s`. The integer witness is
itself a determinant, not an extra hypothesis on expansion terms. -/
theorem mixed_det_scaled (C G : Matrix ι ι ℝ) (s : Finset ι)
    (hC : Dyadic b C) (hG : Divisible q G) :
    ∃ z : ℤ, (2 : ℝ) ^ (b * Fintype.card ι) * (mixed C G s).det =
      (2 : ℝ) ^ ((q + b) * (Fintype.card ι - s.card)) * (z : ℝ) := by
  unfold Dyadic at hC
  unfold Divisible at hG
  choose A hA using hC
  choose B hB using hG
  let Z : Matrix ι ι ℤ := Matrix.of fun i j => if i ∈ s then A i j else B i j
  let d : ι → ℝ := fun i => if i ∈ s then 1 else (2 : ℝ) ^ (q + b)
  have hmat : ((2 : ℝ) ^ b) • mixed C G s =
      Matrix.of (fun i j => d i * (Z.map (fun z => (z : ℝ))) i j) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, mixed_apply, Matrix.of_apply, Matrix.map_apply]
    by_cases hi : i ∈ s
    · simp [Z, d, hi, hA i j]
    · simp [Z, d, hi, hB i j, pow_add, mul_assoc, mul_comm, mul_left_comm]
  have hd : (∏ i, d i) = (2 : ℝ) ^ ((q + b) * (Fintype.card ι - s.card)) := by
    have hf : Finset.univ.filter (fun i : ι => i ∉ s) = sᶜ := by ext; simp
    unfold d
    rw [Finset.prod_ite, hf]
    simp [Finset.card_compl, pow_mul]
  refine ⟨Z.det, ?_⟩
  rw [pow_mul, ← Matrix.det_smul, hmat, Matrix.det_mul_column, hd, Int.cast_det]

/-- Every nonnegative surplus of height gives a genuine integer multiple.
For `k = 1` this says that the determinant is an even integer. -/
theorem mixed_det_multiple (C G : Matrix ι ι ℝ) (s : Finset ι)
    (hC : Dyadic b C) (hG : Divisible q G)
    (hbudget : (q + b) * C.rank + k ≤ q * Fintype.card ι) :
    ∃ z : ℤ, (mixed C G s).det = (2 : ℝ) ^ k * (z : ℝ) := by
  by_cases hs : C.rank < s.card
  · exact ⟨0, by simp [mixed_det_eq_zero_of_rank_lt C G s hs]⟩
  have hr := Nat.mul_le_mul_left (q + b) (le_of_not_gt hs)
  have he : b * Fintype.card ι + k ≤ (q + b) * (Fintype.card ι - s.card) := by
    rw [Nat.mul_sub, Nat.add_mul q b (Fintype.card ι)]
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨z, hz⟩ := mixed_det_scaled C G s hC hG
  refine ⟨(2 : ℤ) ^ t * z, ?_⟩
  apply mul_left_cancel₀ (show (2 : ℝ) ^ (b * Fintype.card ι) ≠ 0 by positivity)
  rw [hz, ht, pow_add, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

/-- Transfer the common power of two through the real determinant expansion. -/
theorem det_add_multiple (C G : Matrix ι ι ℝ)
    (hC : Dyadic b C) (hG : Divisible q G)
    (hbudget : (q + b) * C.rank + k ≤ q * Fintype.card ι) :
    ∃ z : ℤ, (C + G).det = (2 : ℝ) ^ k * (z : ℝ) := by
  choose z hz using fun s => mixed_det_multiple C G s hC hG hbudget
  refine ⟨∑ s : Finset ι, z s, ?_⟩
  rw [det_add_eq_sum_mixed, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => hz s

/-- A determinant strictly between zero and two in absolute value cannot
be an even integer. The rank is the actual real rank of the matrix `C`. -/
theorem rank_height (C G : Matrix ι ι ℝ) (hC : Dyadic b C) (hG : Divisible q G)
    (hpos : 0 < |(C + G).det|) (hsmall : |(C + G).det| < 2) :
    q * Fintype.card ι ≤ (q + b) * C.rank := by
  by_contra h
  obtain ⟨z, hz⟩ := det_add_multiple (k := 1) C G hC hG (by omega)
  have hn : z ≠ 0 := by
    intro hzero
    simp [hz, hzero] at hpos
  have hp : 0 < |z| := abs_pos.mpr hn
  have h1 : (1 : ℤ) ≤ |z| := by omega
  have hreal : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast h1
  rw [hz, pow_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsmall
  linarith

/-- Algebraic part of the identity-matrix obstruction. -/
theorem rank_height_of_decomposition (C G L : Matrix ι ι ℝ)
    (hC : Dyadic b C) (hG : Divisible q G)
    (hdecomp : (1 : Matrix ι ι ℝ) = C + G + L)
    (hpos : 0 < |(1 - L).det|) (hsmall : |(1 - L).det| < 2) :
    q * Fintype.card ι ≤ (q + b) * C.rank := by
  have h : (1 : Matrix ι ι ℝ) - L = C + G := sub_eq_iff_eq_add.mpr hdecomp
  rw [h] at hpos hsmall
  exact rank_height C G hC hG hpos hsmall

section Families

variable {α : Type*}

omit [DecidableEq ι] in
/-- Subadditivity follows from the inclusion of ranges of linear maps. -/
theorem rank_add_le (A B : Matrix ι ι ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [DecidableEq ι] in
theorem rank_sum_le (C : α → Matrix ι ι ℝ) (s : Finset α) :
    (∑ a ∈ s, C a).rank ≤ ∑ a ∈ s, (C a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le _ _).trans (Nat.add_le_add (Nat.le_refl _) ih)

variable [Fintype α]

omit [Fintype ι] [DecidableEq ι] in
theorem dyadic_sum (C : α → Matrix ι ι ℝ) (hC : ∀ a, Dyadic b (C a)) :
    Dyadic b (∑ a, C a) := by
  intro i j
  choose z hz using fun a => hC a i j
  refine ⟨∑ a, z a, ?_⟩
  rw [Matrix.sum_apply, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun a _ => hz a

/-- Each index counts one actual summand, including repeated matrices.
No rank estimate for their sum is required as input. -/
theorem rank_height_sum_of_decomposition (C : α → Matrix ι ι ℝ) (G L : Matrix ι ι ℝ)
    (hC : ∀ a, Dyadic b (C a)) (hG : Divisible q G)
    (hdecomp : (1 : Matrix ι ι ℝ) = (∑ a, C a) + G + L)
    (hpos : 0 < |(1 - L).det|) (hsmall : |(1 - L).det| < 2) :
    q * Fintype.card ι ≤ (q + b) * ∑ a, (C a).rank := by
  exact (rank_height_of_decomposition _ G L (dyadic_sum C hC) hG hdecomp hpos hsmall).trans
    (Nat.mul_le_mul_left _ (rank_sum_le C Finset.univ))

end Families

end

end PNP.Determinant
