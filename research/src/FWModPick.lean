import PNP.WeightedDet
import Mathlib.Data.ZMod.Basic

/-!
Equality case of the mixed-row determinant argument.  The expansion,
scaled determinant identity and window argument are adapted from the
private lemmas and proof in PNP/WeightedDet.lean.  We keep the actual
integral rows and pick one term whose determinant is not an even integer.
-/
namespace FinalWeave.Pick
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

private theorem witness [Fintype α] (C : α → Matrix ι ι ℝ) (G L : Matrix ι ι ℝ)
    (hd : (1 : Matrix ι ι ℝ) = (∑ i, C i) + G + L)
    (hp : 0 < |(1-L).det|) (hs : |(1-L).det| < 2) :
    ∃ f : ι → Option α, ¬ ∃ z : ℤ, (mixed C G f).det = 2 * (z : ℝ) := by
  by_contra! even
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (1 - L).det = 2 * (z : ℝ) := by
    choose z hz using even
    have eq : (1 : Matrix ι ι ℝ) - L = (∑ i, C i) + G := sub_eq_iff_eq_add.mpr hd
    refine ⟨∑ f, z f, ?_⟩
    rw [eq, det_eq_sum_mixed, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => hz f
  have hn : z ≠ 0 := by
    intro hzero
    simp [hz, hzero] at hp
  have positive : 0 < |z| := abs_pos.mpr hn
  have hi : (1 : ℤ) ≤ |z| := by omega
  have hreal : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hi
  rw [hz, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  linarith

private theorem scaled (q : ℕ) (b : α → ℕ) (C : α → Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (Z : α → Matrix ι ι ℤ) (f : ι → Option α)
    (hz : ∀ i r j, (2 : ℝ)^(b i)*C i r j = (Z i r j : ℝ))
    (hG : PNP.Determinant.Divisible q G) :
    ∃ Z' : Matrix ι ι ℤ,
      (2 : ℝ) ^ (∑ r, weight q b (f r)) * (mixed C G f).det =
        (2 : ℝ) ^ (q * Fintype.card ι) * (Z'.det : ℝ) ∧
      ∀ r i, f r=some i → ∀ j, Z' r j = Z i r j := by
  unfold PNP.Determinant.Divisible at hG
  choose g hg using hG
  let row : Option α → ι → ι → ℤ := fun o r j =>
    match o with
    | none => g r j
    | some i => Z i r j
  let Z' : Matrix ι ι ℤ := Matrix.of (fun r j => row (f r) r j)
  have hmat : Matrix.of (fun r j => (2 : ℝ) ^ weight q b (f r) * mixed C G f r j) =
      (2 : ℝ) ^ q • Z'.map (fun x => (x : ℝ)) := by
    ext r j
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    cases h : f r with
    | none =>
      simp only [mixed, Matrix.of_apply, h, source, weight, pow_zero, one_mul, Z', row]
      exact hg r j
    | some i =>
      simp only [mixed, Matrix.of_apply, h, source, weight, pow_add, mul_assoc, hz, Z', row]
  refine ⟨Z', ?_, ?_⟩
  · rw [← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_column, hmat, Matrix.det_smul,
      pow_mul, Int.cast_det]
  intro r i h j
  simp only [Z', Matrix.of_apply, h, row]

private theorem exponent (m n : ℕ) (z : ℤ) (d : ℝ)
    (sc : (2 : ℝ)^m * d = 2^n * (z : ℝ))
    (odd : ¬∃ t : ℤ, d=2*(t : ℝ)) : n ≤ m := by
  by_contra! h
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
  refine odd ⟨(2 : ℤ)^u * z,?_⟩
  apply mul_left_cancel₀ (show (2 : ℝ)^m ≠ 0 by positivity)
  rw [sc,hu,pow_add,pow_succ,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  ring

private theorem saturated [Fintype α] [DecidableEq α] (q : ℕ) (b w : α → ℕ)
    (C : α → Matrix ι ι ℝ) (G : Matrix ι ι ℝ) (f : ι → Option α)
    (hq : 0<q) (hr : ∀ i, (C i).rank ≤ w i)
    (ne : (mixed C G f).det ≠ 0)
    (reached : q * Fintype.card ι ≤ ∑ r, weight q b (f r))
    (pay : (∑ i, (q+b i)*w i) = q * Fintype.card ι) :
    (∑ r, weight q b (f r)) = q * Fintype.card ι ∧
    ∀ i, (Finset.univ.filter (fun r => f r=some i)).card = w i := by
  let count := fun i => (Finset.univ.filter (fun r => f r=some i)).card
  have cap (i : α) : count i ≤ w i := by
    refine le_trans (PNP.Determinant.card_le_rank_of_rows_eq (C i) (mixed C G f) _ ?_ ne) (hr i)
    intro r h j
    simp only [mixed, Matrix.of_apply, (Finset.mem_filter.mp h).2, source]
  have total : (∑ r, weight q b (f r)) = ∑ i, (q+b i)*count i := by
    rw [← Finset.sum_fiberwise' Finset.univ f (weight q b), Fintype.sum_option]
    simp only [weight, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have term (i : α) (_ : i ∈ Finset.univ) := Nat.mul_le_mul_left (q+b i) (cap i)
  have eq := le_antisymm (Finset.sum_le_sum term)
    (show (∑ i, (q+b i)*w i) ≤ ∑ i, (q+b i)*count i by rw [pay, ←total]; exact reached)
  refine ⟨total.trans (eq.trans pay),fun i => ?_⟩
  apply le_antisymm (cap i)
  by_contra! smaller
  have strict := Finset.sum_lt_sum term
    ⟨i,Finset.mem_univ i, Nat.mul_lt_mul_of_pos_left smaller (by omega)⟩
  exact strict.ne eq

theorem pick [Fintype α] [DecidableEq α] (q : ℕ) (b w : α → ℕ)
    (C : α → Matrix ι ι ℝ) (G L : Matrix ι ι ℝ) (Z : α → Matrix ι ι ℤ)
    (hq : 0<q) (hz : ∀ i r j, (2:ℝ)^(b i)*C i r j = (Z i r j : ℝ))
    (hr : ∀ i, (C i).rank ≤ w i) (hG : PNP.Determinant.Divisible q G)
    (hd : (1:Matrix ι ι ℝ)=(∑ i,C i)+G+L)
    (hp : 0 < |(1-L).det|) (hs : |(1-L).det| < 2)
    (pay : (∑ i,(q+b i)*w i)=q*Fintype.card ι) :
    ∃ (f : ι → Option α) (T : Matrix ι ι (ZMod 2)), T.det ≠ 0 ∧
      (∀ i, (Finset.univ.filter (fun r => f r=some i)).card = w i) ∧
      ∀ r i, f r=some i → ∀ j, T r j = (Z i r j : ZMod 2) := by
  obtain ⟨f,odd⟩ := witness C G L hd hp hs
  obtain ⟨z,sc,rows⟩ := scaled q b C G Z f hz hG
  have ne : (mixed C G f).det ≠ 0 :=
    fun h => odd ⟨0, by rw [h, Int.cast_zero, mul_zero]⟩
  have ⟨atCap,counts⟩ := saturated q b w C G f hq hr ne (exponent _ _ _ _ sc odd) pay
  rw [atCap] at sc
  have value := mul_left_cancel₀
    (show (2 : ℝ)^(q * Fintype.card ι) ≠ 0 by positivity) sc
  refine ⟨f,z.map (fun x => (x : ZMod 2)),?_,counts,?_⟩
  · rw [← Int.cast_det]
    intro zero
    obtain ⟨t,eq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.det 2).mp zero
    refine odd ⟨t,?_⟩
    rw [value,eq,Int.cast_mul]
    norm_num
  intro r i g j
  rw [Matrix.map_apply,rows r i g j]

end
end FinalWeave.Pick
#print axioms FinalWeave.Pick.pick
