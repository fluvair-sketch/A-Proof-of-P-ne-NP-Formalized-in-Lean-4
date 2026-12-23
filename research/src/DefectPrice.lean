import DefectCore

/-! A non-diagonal comparison with signed contributions of arbitrary
dyadic heights. The determinant test is applied AFTER the integer
change of basis. Its effect on the total error is part of the proof. -/
namespace DefectTensor
noncomputable section
open PNP PNP.Determinant
open scoped Classical
variable {n q : ℕ} {P : Prop}

theorem mass (n : ℕ) : (∑ i, ∑ j, |undo n i j|) = (3:ℝ)^n := by
  have row (u : Axis n) : (∑ v, |undo n u v|) =
      ∏ i, ∑ t : Bool, |invBit (u i) t| := by
    rw [Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i t => |invBit (u i) t|)]
    simp only [undo, Matrix.of_apply, Finset.abs_prod]
  simp_rw [row]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun _ s => ∑ t : Bool, |invBit s t|)]
  have ha : (∑ s : Bool, ∑ t : Bool, |invBit s t|) = 3 := by
    norm_num [Fintype.sum_bool,invBit]
  simp only [ha,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem tolerance (hn : 0 < n) (hq : 4*n ≤ q) :
    (2:ℝ)^n * 3^n * (1/2^q) < 1/2 := by
  have pow2 : (2 : ℝ) ≤ 2^n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n from hn)
  rw [← mul_div_assoc, mul_one]
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
  rw [one_mul]
  calc
    _ ≤ (2:ℝ)^n * 3^n * 2^n := mul_le_mul_of_nonneg_left pow2 (by positivity)
    _ = (12:ℝ)^n := by rw [← mul_pow,← mul_pow]; norm_num
    _ < (2:ℝ)^(4*n) := by
      rw [pow_mul]
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne'
    _ ≤ (2:ℝ)^q := pow_le_pow_right₀ (by norm_num) hq

theorem distortion (L : Mat n) {ε : ℝ} (hL : ∀ i j, |L i j| ≤ ε) :
    (∑ i, ∑ j, |(undo n * L) i j|) ≤ (2:ℝ)^n * 3^n * ε := by
  calc
    _ ≤ ∑ i, ∑ _j : Axis n, (∑ k, |undo n i k|) * ε := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hL k j) (abs_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ,axis_size,nsmul_eq_mul,Nat.cast_pow,
        Nat.cast_ofNat, ← Finset.mul_sum, ← Finset.sum_mul,mass,mul_assoc]

theorem integral (i j : Axis n) : ∃ z : ℤ, undo n i j = (z:ℝ) := by
  have small (a b : Bool) : ∃ z : ℤ, invBit a b = (z:ℝ) := by
    cases a <;> cases b
    · exact ⟨0,by simp [invBit]⟩
    · exact ⟨1,by simp [invBit]⟩
    · exact ⟨1,by simp [invBit]⟩
    · exact ⟨-1,by simp [invBit]⟩
  choose z hz using small
  refine ⟨∏ k, z (i k) (j k),?_⟩
  simp only [undo,Matrix.of_apply,hz,Int.cast_prod]

theorem keeps_height {b : ℕ} {C : Mat n} (h : Dyadic b C) :
    Dyadic b (undo n * C) := by
  intro i j
  choose a ha using integral (n:=n) i
  choose z hz using fun k => h k j
  refine ⟨∑ k, a k * z k,?_⟩
  rw [Matrix.mul_apply,Finset.mul_sum,Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm,hz,ha,Int.cast_mul]

theorem keeps_lattice {G : Mat n} (h : Divisible q G) :
    Divisible q (undo n * G) := by
  intro i j
  choose a ha using integral (n:=n) i
  choose z hz using fun k => h k j
  refine ⟨∑ k, a k * z k,?_⟩
  rw [Matrix.mul_apply,Int.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hz,ha,Int.cast_mul,mul_left_comm]

/-- Slice of a tensor decomposition. A third-leg scalar may already
be absorbed into C; it is the resulting height that is charged. -/
theorem lower {α : Type} [Fintype α] (h : ¬P) (hn : 0 < n) (hq : 4*n ≤ q)
    (b : α → ℕ) (C : α → Mat n) (G L : Mat n)
    (hc : ∀ i, Dyadic (b i) (C i)) (hg : Divisible q G)
    (hl : ∀ i j, |L i j| ≤ 1 / (2:ℝ)^q)
    (eq : slice P n = (∑ i, C i) + G + L) :
    q * 2^n ≤ ∑ i, (q + b i) * (C i).rank := by
  have win := Analytic.det_window_of_sum_lt_half (undo n * L)
    (lt_of_le_of_lt (distortion L hl) (tolerance hn hq))
  have iden := (inverse h n).symm
  rw [eq,Matrix.mul_add,Matrix.mul_add,Matrix.mul_sum] at iden
  have lo := WeightedDet.bound q b (fun i => undo n * C i) _ _
    (fun i => keeps_height (hc i)) (keeps_lattice hg) iden win.1 win.2
  rw [axis_size] at lo
  exact lo.trans (Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (Matrix.rank_mul_le_right _ _))

/-- Attainability in the same signed rank/height model. -/
def attainable (P : Prop) (n q k : ℕ) : Prop :=
  ∃ (m : ℕ) (b : Fin m → ℕ) (C : Fin m → Mat n) (G L : Mat n),
    (∀ i, Dyadic (b i) (C i)) ∧ Divisible q G ∧
    (∀ i j, |L i j| ≤ 1 / (2:ℝ)^q) ∧
    slice P n = (∑ i, C i) + G + L ∧
    (∑ i, (q + b i) * (C i).rank) = k

theorem exact_price (P : Prop) (hn : 0 < n) (hq : 4*n ≤ q) :
    IsLeast {k | attainable P n q k} (if P then 0 else q * 2^n) := by
  constructor
  · refine ⟨1,fun _ => 0,fun _ => slice P n,0,0,?_,?_,?_,?_,?_⟩
    · intro _ i j
      simp only [slice,Matrix.of_apply,T,gap_eq]
      split
      · exact ⟨0,by simp⟩
      · exact ⟨1,by simp⟩
    · exact fun _ _ => ⟨0,by simp⟩
    · intro i j
      rw [Matrix.zero_apply,abs_zero]
      positivity
    · rw [Fin.sum_univ_one,add_zero,add_zero]
    · rw [Fin.sum_univ_one,add_zero]
      by_cases p : P
      · rw [when_open p,Matrix.rank_zero,mul_zero,ite_eq_left p]
      · rw [ite_eq_right p,rank_closed p]
  · rintro k ⟨m,b,C,G,L,hc,hg,hl,eq,rfl⟩
    split
    · exact Nat.zero_le _
    · next h => exact lower h hn hq b C G L hc hg hl eq

end
end DefectTensor
