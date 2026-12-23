import WeavingLattice

/-!
# One extra bit of entrywise accuracy at the original price

Only the *small* aggregate error is tightened. The large lattice still
has mesh 2^q, and all fees use q. We do not assume that a witness for
one precision is available at a different one.
-/

namespace WeavingPaper.Lattice
open PNP.Determinant
noncomputable section
variable {ι α : Type} [Fintype ι] [DecidableEq ι]

private theorem unit_size (a : ℝ) (int : ∃ z : ℤ, a=(z:ℝ))
    (window : 0 < |a| ∧ |a| < 2) : |a| = 1 := by
  obtain ⟨z,rfl⟩ := int
  have lower : (0:ℤ) < |z| := by exact_mod_cast window.1
  have upper : |z| < (2:ℤ) := by exact_mod_cast window.2
  exact_mod_cast (show |z| = (1:ℤ) by omega)

/-- If D=(aI+D)L and |a|=1, a nonzero grid entry forces
    1 ≤ (2^q+n) ε.  The bound uses the actual largest entry. -/
theorem amplification {q : ℕ} (D L : Matrix ι ι ℝ) (a : ℝ) (ha : |a|=1)
    (grid : Dyadic q D) (law : D = D*L + a • L)
    {ε : ℝ} (hε : 0 ≤ ε) (small : ∀ i j, |L i j| ≤ ε)
    (nz : D ≠ 0) : 1 ≤ ((2:ℝ)^q + Fintype.card ι) * ε := by
  have ex : ∃ i j, D i j ≠ 0 := by
    by_contra! no
    exact nz (Matrix.ext fun i j => no i j)
  obtain ⟨s,t,st⟩ := ex
  obtain ⟨⟨i,j⟩,_,maximal⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (ι × ι))
      (fun p => |D p.1 p.2|) ⟨(s,t), Finset.mem_univ _⟩
  have biggest (u v : ι) : |D u v| ≤ |D i j| := maximal (u,v) (Finset.mem_univ _)
  have pos := (abs_pos.mpr st).trans_le (biggest s t)
  have step : 1 ≤ (2:ℝ)^q * |D i j| := by
    obtain ⟨z,hz⟩ := grid i j
    have n : z ≠ 0 := by
      intro empty
      rw [empty,Int.cast_zero] at hz
      exact (mul_ne_zero (by positivity) (abs_pos.mp pos)) hz
    have l : (1:ℤ) ≤ |z| := by have := abs_pos.mpr n; omega
    rw [← abs_of_pos (show 0 < (2:ℝ)^q by positivity), ← abs_mul, hz]
    exact_mod_cast l
  have v : |(D*L) i j| ≤ (Fintype.card ι:ℝ) * (|D i j| * ε) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun (k : ι) _ =>
      mul_le_mul (biggest i k) (small k j) (abs_nonneg _) (abs_nonneg _))
    simpa [abs_mul] using h
  have ij := congrArg (fun B : Matrix ι ι ℝ => B i j) law
  have v' : |(a • L) i j| ≤ ε := by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ha, one_mul]
    exact small i j
  have bound : |D i j| ≤ (Fintype.card ι:ℝ) * (|D i j| * ε) + ε := by
    calc
      _ = |(D*L) i j + (a • L) i j| := congrArg abs ij
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add v v')
  apply le_of_mul_le_mul_left _ pos
  linarith only [bound, mul_le_mul_of_nonneg_right step hε]

variable [Fintype α]

/-- At or below the diagonal charge, L must vanish throughout the
    strict window ε < 1/(2^q + n). -/
theorem strict_window {q : ℕ} {b : α → ℕ} {C : α → Matrix ι ι ℝ}
    (hC : ∀ i, Dyadic (b i) (C i))
    (cap : ∑ i, (q+b i) * (C i).rank ≤ q * Fintype.card ι)
    {G L : Matrix ι ι ℝ} (hG : Divisible q G)
    (eq : (1 : Matrix ι ι ℝ) = (∑ i, C i)+G+L)
    {ε : ℝ} (nonneg : 0 ≤ ε) (small : ∀ i j, |L i j| ≤ ε)
    (window : (Fintype.card ι:ℝ)^2 * ε ≤ 1/4)
    (narrow : ((2:ℝ)^q + Fintype.card ι) * ε < 1) :
    L = 0 := by
  let B := (1 : Matrix ι ι ℝ)-L
  let a := B.det
  let D := B.adjugate - a • (1 : Matrix ι ι ℝ)
  have data : B = (∑ i, C i)+G := sub_eq_iff_eq_add.mpr eq
  have integer : ∃ z : ℤ, a=(z:ℝ) := by
    unfold a
    rw [data]
    exact integral hC cap hG
  have unit : |a|=1 := unit_size _ integer (PNP.Analytic.det_window L small window)
  have grid : Dyadic q D := by
    have base : Dyadic q B.adjugate := by rw [data]; exact cofactor hC cap hG
    obtain ⟨c,hc⟩ := integer
    intro i j
    obtain ⟨z,hz⟩ := base i j
    by_cases h : i = j
    · subst j
      refine ⟨z-(2:ℤ)^q*c, ?_⟩
      simp [D, hc, mul_sub, hz]
    refine ⟨z, ?_⟩
    simp [D, h, hz]
  have law : D = D*L + a • L := by
    have m : B.adjugate * (1 - L) = a • (1 : Matrix ι ι ℝ) := Matrix.adjugate_mul B
    rw [Matrix.mul_sub, Matrix.mul_one] at m
    unfold D
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_add_cancel]
    exact sub_eq_iff_eq_add.mpr (by rw [← m]; abel)
  have zero : D = 0 := by
    by_contra nz
    exact (not_le.mpr narrow) (amplification D L a unit grid law nonneg small nz)
  rw [zero,zero_mul,zero_add] at law
  have pos : a ≠ 0 := abs_pos.mp (by rw [unit]; norm_num)
  ext i j
  have h := congrArg (fun B : Matrix ι ι ℝ => B i j) law.symm
  change a * L i j = 0 at h
  exact (mul_eq_zero.mp h).resolve_left pos

end
end WeavingPaper.Lattice
