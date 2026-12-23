import FiberEnergy

/-! # Detecting a split in the common kernel of a family of Walsh characters

The shadow is a scaled indicator of the common kernel. Its projected square
involves the entire Gram matrix, not just the individual character energies.
-/

namespace SpanDefect
open GateSelf WalshCube TraceSum FiberEnergy
open scoped Classical
noncomputable section

variable {r : ℕ} {Y : Type}

def shadow (A : Finset (Vec r)) (v : Vec r) : ℚ :=
  ∑ u : Submodule.span F (A : Set (Vec r)), chi (u : Vec r) v

theorem split_iff (W : Vec r → Y) (A : Finset (Vec r)) :
    0 < residual W (shadow A) ↔ ∃ v w, W v = W w ∧ listens A v ∧ ¬ listens A w := by
  rw [detects]
  constructor
  · rintro ⟨v, w, he, hne⟩
    by_cases hv : listens A v
    · refine ⟨v, w, he, hv, ?_⟩
      intro hw
      simp [shadow, or_kernel, hv, hw] at hne
    · refine ⟨w, v, he.symm, ?_, hv⟩
      by_contra hw
      simp [shadow, or_kernel, hv, hw] at hne
  · rintro ⟨v, w, he, hv, hw⟩
    refine ⟨v, w, he, ?_⟩
    unfold shadow
    rw [or_kernel, or_kernel, ite_eq_left hv, ite_eq_right hw]
    have nz : (Fintype.card (Submodule.span F (A : Set (Vec r))) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact nz.symm

/-- The normalized inner product of two fiber-averaged characters. -/
def gram (W : Vec r → Y) (u t : Vec r) : ℚ :=
  (∑ y ∈ classes W, (∑ v ∈ fiber W y, chi u v) * (∑ v ∈ fiber W y, chi t v) /
    ((fiber W y).card : ℚ)) / volume r

private theorem chi_swap (u v : Vec r) : chi u v = chi v u := by
  have h : dot u v = dot v u := by
    unfold dot
    exact Finset.sum_congr rfl (fun i _ => mul_comm (u i) (v i))
  unfold chi
  rw [h]

theorem row_orth (u t : Vec r) :
    (∑ v, chi u v * chi t v) = if u = t then volume r else 0 := by
  calc
    _ = ∑ v, chi v u * chi v t := by
      apply Finset.sum_congr rfl
      intro v _
      rw [chi_swap u v, chi_swap t v]
    _ = _ := WalshCube.orth u t

/-- Before projection, only the diagonal pairs contribute. -/
theorem sum_norm (S : Submodule F (Vec r)) (T : Finset S) :
    (∑ v, (∑ u ∈ T, chi u.val v) ^ 2) / volume r = (T.card : ℚ) := by
  apply (div_eq_iff (volpos r).ne').mpr
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [← Finset.sum_comm_cycle, ← nsmul_eq_mul]
  apply Finset.sum_eq_card_nsmul
  intro u hu
  rw [Finset.sum_eq_single_of_mem u hu]
  · simp only [chi_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, volume]
  · intro t _ ht
    have hne : u.val ≠ t.val := fun e => ht (Subtype.ext e.symm)
    rw [row_orth, ite_eq_right hne]

private theorem sum_projected (W : Vec r → Y) (S : Submodule F (Vec r)) (T : Finset S) :
    projected W (fun v => ∑ u ∈ T, chi u.val v) =
      ∑ u ∈ T, ∑ t ∈ T, gram W u.val t.val := by
  have expand (y : Y) :
      (∑ v ∈ fiber W y, ∑ u ∈ T, chi u.val v) ^ 2 / ((fiber W y).card : ℚ) =
        ∑ u ∈ T, ∑ t ∈ T, (∑ v ∈ fiber W y, chi u.val v) *
          (∑ v ∈ fiber W y, chi t.val v) / ((fiber W y).card : ℚ) := by
    rw [Finset.sum_comm, pow_two, Finset.sum_mul_sum]
    simp_rw [sum_div_rat]
  unfold projected gram
  simp_rw [expand]
  rw [← Finset.sum_comm_cycle]
  simp_rw [sum_div_rat]

private theorem sum_residual (W : Vec r → Y) (S : Submodule F (Vec r)) (T : Finset S) :
    residual W (fun v => ∑ u ∈ T, chi u.val v) =
      (T.card : ℚ) - ∑ u ∈ T, ∑ t ∈ T, gram W u.val t.val := by
  rw [pythagoras, sum_norm S T, sum_projected W S T]

/-- The exact defect includes every off-diagonal entry of the projected Gram matrix. -/
theorem defect (W : Vec r → Y) (A : Finset (Vec r)) :
    residual W (shadow A) = (Fintype.card (Submodule.span F (A : Set (Vec r))) : ℚ) -
      ∑ u : Submodule.span F (A : Set (Vec r)),
        ∑ t : Submodule.span F (A : Set (Vec r)), gram W u.val t.val := by
  unfold shadow
  have h := sum_residual W (Submodule.span F (A : Set (Vec r))) Finset.univ
  rw [Finset.card_univ] at h
  exact h

private theorem gram_bound (W : Vec r → Y) (u t : Vec r) :
    gram W u t + gram W u t ≤ energy W u + energy W t := by
  unfold gram energy volume
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (volpos r).le
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have bound (a b : ℚ) : a * b + a * b ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  exact bound _ _

private theorem gram_sum_bound (W : Vec r → Y) (S : Submodule F (Vec r)) (T : Finset S) :
    (∑ u ∈ T, ∑ t ∈ T, gram W u.val t.val) ≤
      (T.card : ℚ) * ∑ u ∈ T, energy W u.val := by
  have h : (∑ u ∈ T, ∑ t ∈ T, (gram W u.val t.val + gram W u.val t.val)) ≤
      ∑ u ∈ T, ∑ t ∈ T, (energy W u.val + energy W t.val) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun t _ => gram_bound W u.val t.val
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
  linarith only [h]

/-- Small total energy away from zero suffices for a split, without any
assumption that the projections of distinct characters are orthogonal. -/
theorem split_of_energy_lt_one (W : Vec r → Y) (A : Finset (Vec r))
    (hcard : 1 < Fintype.card (Submodule.span F (A : Set (Vec r))))
    (henergy : (∑ u ∈ Finset.univ.erase (0 : Submodule.span F (A : Set (Vec r))),
      energy W u.val) < 1) :
    ∃ v w, W v = W w ∧ listens A v ∧ ¬ listens A w := by
  let S := Submodule.span F (A : Set (Vec r))
  let T : Finset S := Finset.univ.erase 0
  have pos : 0 < (T.card : ℚ) := by
    unfold T
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : S)), Finset.card_univ]
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hcard)
  have hpos : 0 < residual W (fun v => ∑ u ∈ T, chi u.val v) := by
    rw [sum_residual W S T, sub_pos]
    apply (gram_sum_bound W S T).trans_lt
    simpa only [mul_one] using mul_lt_mul_of_pos_left henergy pos
  have erase (x : Vec r) : (∑ u ∈ T, chi u.val x) = shadow A x - 1 := by
    unfold T
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : S))]
    change shadow A x - chi 0 x = _
    rw [zero_char]
  apply (split_iff W A).mp
  rw [detects] at hpos ⊢
  obtain ⟨v, w, he, hne⟩ := hpos
  refine ⟨v, w, he, fun eq => hne ?_⟩
  rw [erase, erase, eq]

end
end SpanDefect
