import PNP.Replay

/-! Rigidity at one lost channel. The granularity argument does
not require the analytic small-error window. In particular it
applies before the height-weighted comparison is made. -/
namespace DefectTensor
noncomputable section
open PNP PNP.Determinant
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {q b : ℕ}
abbrev Sq (ι : Type) := Matrix ι ι ℝ

private theorem integral_residual {G : Sq ι} (g : Divisible q G) :
    Dyadic 0 (1 - G) := by
  intro i j
  obtain ⟨z,hz⟩ := g i j
  by_cases same : i = j
  · subst j
    exact ⟨1 - (2:ℤ)^q * z,by simp [hz]⟩
  · exact ⟨0 - (2:ℤ)^q * z,by simp [hz,same]⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem raise_height {a : ℕ} (h : a ≤ b) {C : Sq ι} (c : Dyadic a C) :
    Dyadic b C := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  intro i j
  obtain ⟨z,hz⟩ := c i j
  exact ⟨(2:ℤ)^d*z,by rw [add_comm a,pow_add,mul_assoc,hz]; norm_cast⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem discrete_zero (lt : b < q) {L : Sq ι}
    (d : Dyadic b L) (e : ∀ i j, |L i j| ≤ 1 / (2:ℝ)^q) : L = 0 := by
  ext i j
  obtain ⟨z,hz⟩ := d i j
  have small : |(z:ℝ)| < 1 := by
    rw [← hz,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^b)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (e i j) (by positivity)) ?_
    rw [← mul_div_assoc,mul_one,div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) lt
  have zero : z = 0 := by
    have absZ : |z| < (1:ℤ) := by exact_mod_cast small
    rw [abs_lt] at absZ
    omega
  rw [zero,Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

/-- No loss of real rank with sub-q dyadic precision, even
with a lattice correction of arbitrarily large magnitude. -/
theorem rigid (lt : b < q) {C G L : Sq ι}
    (c : Dyadic b C) (g : Divisible q G)
    (e : ∀ i j, |L i j| ≤ 1 / (2:ℝ)^q) (eq : 1 = C + G + L) :
    L = 0 ∧ C.rank = Fintype.card ι := by
  have hz : L = 0 := by
    apply discrete_zero lt _ e
    have h : L = (1 - G) - C := by
      rw [eq,add_right_comm,add_sub_cancel_right,add_comm,add_sub_cancel_right]
    have a := raise_height (Nat.zero_le b) (integral_residual g)
    intro i j
    obtain ⟨u,hu⟩ := a i j
    obtain ⟨v,hv⟩ := c i j
    refine ⟨u-v,?_⟩
    rw [h,Matrix.sub_apply,mul_sub,hu,hv,Int.cast_sub]
  rw [hz,add_zero] at eq
  have hc : Dyadic 0 C := (sub_eq_iff_eq_add.mpr eq : 1-G=C) ▸ integral_residual g
  have lo := Determinant.rank_height C G hc g (by rw [← eq,Matrix.det_one];norm_num)
    (by rw [← eq,Matrix.det_one];norm_num)
  rw [add_zero] at lo
  exact ⟨hz,le_antisymm (Matrix.rank_le_card_width C)
    (Nat.le_of_mul_le_mul_left lo (by omega))⟩

theorem deep_term (pos : 0 < q) (a : α → ℕ) (C : α → Sq ι) (G L : Sq ι)
    (c : ∀ i, Dyadic (a i) (C i)) (g : Divisible q G)
    (e : ∀ i j, |L i j| ≤ 1 / (2:ℝ)^q)
    (eq : 1 = (∑ i, C i) + G + L)
    (lost : (∑ i, (C i).rank) < Fintype.card ι) :
    ∃ i, q ≤ a i ∧ 0 < (C i).rank := by
  by_contra! no
  have common : ∀ i, Dyadic (q-1) (C i) := by
    intro i
    by_cases low : a i < q
    · exact raise_height (by omega) (c i)
    · have r : (C i).rank = 0 := Nat.eq_zero_of_le_zero (no i (le_of_not_gt low))
      have h : C i = 0 := by
        rw [Matrix.rank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at r
        apply Matrix.mulVec_injective
        funext v
        change (C i).mulVecLin v = (0 : Sq ι).mulVecLin v
        rw [r,Matrix.mulVecLin_zero]
      rw [h]
      exact fun _ _ => ⟨0,by simp⟩
  have full := (rigid (by omega : q-1 < q) (dyadic_sum C common) g e eq).2
  exact (lt_irrefl _ ((rank_sum_le C Finset.univ).trans_lt (lost.trans_eq full.symm)))

/-- Sharp one-unit case: every optimal rank-(d-1) family spends
exactly q extra bits on one rank-one term and none on any other
nonzero term. No sparsity or sign restriction on its basis. -/
theorem forced_cost (pos : 0 < q) (a : α → ℕ) (C : α → Sq ι) (G L : Sq ι)
    (c : ∀ i, Dyadic (a i) (C i)) (g : Divisible q G)
    (e : ∀ i j, |L i j| ≤ 1 / (2:ℝ)^q)
    (eq : 1 = (∑ i, C i) + G + L)
    (lost : (∑ i, (C i).rank) + 1 = Fintype.card ι)
    (budget : (∑ i, (q + a i) * (C i).rank) ≤ q * Fintype.card ι) :
    ∃ i, a i = q ∧ (C i).rank = 1 ∧
      ∀ j, j ≠ i → 0 < (C j).rank → a j = 0 := by
  classical
  obtain ⟨i,high,r⟩ := deep_term pos a C G L c g e eq (by omega)
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum] at budget
  rw [← lost,Nat.mul_add,mul_one] at budget
  have total : (∑ j, a j * (C j).rank) ≤ q := Nat.le_of_add_le_add_left budget
  have one := (Finset.single_le_sum (f := fun j => a j * (C j).rank)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans total
  have same : a i = q := by
    have h := Nat.mul_le_mul_left (a i) (show 1 ≤ (C i).rank from r)
    omega
  rw [same] at one
  have r1 : (C i).rank = 1 := le_antisymm
    (Nat.le_of_mul_le_mul_left (by rw [mul_one];exact one) pos) r
  refine ⟨i,same,r1,fun j diff rn => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),same,r1,mul_one] at total
  have small := Finset.single_le_sum (f := fun j => a j * (C j).rank)
    (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨diff,Finset.mem_univ j⟩)
  have z : a j * (C j).rank = 0 := by omega
  exact (Nat.mul_eq_zero.mp z).resolve_right rn.ne'

end
end DefectTensor
