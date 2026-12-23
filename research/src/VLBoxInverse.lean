import VLCommutator

/-!
If the nonzero entries of P advance a bounded integer potential, the
geometric series for (1-P)^(-1) stops after that many steps, regardless
of the dimension. All bounds are scalar, with no rational rounding.
-/
namespace VerifierLift.Lattice
noncomputable section
open scoped Classical
open VerifierLift.Orbit (Sq Thin)
variable {I : Type} [Fintype I] [DecidableEq I] {L b : ℕ}

def Coeff (b : ℕ) (x : ℝ) := (∃ z : ℤ, x=(z:ℝ)) ∧ |x|≤(b:ℝ)
theorem zero (b : ℕ) : Coeff b 0 := ⟨⟨0,by simp⟩,by simp⟩
theorem one (h : 1≤b) : Coeff b 1 := ⟨⟨1,by simp⟩,by rw [abs_one];exact_mod_cast h⟩
theorem Coeff.neg {x : ℝ} (h : Coeff b x) : Coeff b (-x) := by
  obtain ⟨⟨z,hz⟩,bound⟩ := h
  exact ⟨⟨-z,by rw [hz,Int.cast_neg]⟩,by rwa [abs_neg]⟩

theorem coeff_of_thin {x : ℝ} (h : Thin x) : Coeff 1 x := by
  rcases h with h|h|h
  · rw [h];exact zero _
  · rw [h];exact one le_rfl
  · rw [h];exact (one (le_refl 1)).neg

def ladder (P : Sq I) : ℕ → Sq I
  | 0 => 1
  | l+1 => 1+P*ladder P l

theorem rising (P : Sq I) (height : I → ℕ)
    (step : ∀ i j, P i j≠0 → height i<height j) (l : ℕ) :
    ∀ i j, (P^l) i j≠0 → height i+l ≤ height j := by
  induction l with
  | zero =>
    intro i j nz
    by_cases e : i=j
    · simp [e]
    · simp [Matrix.one_apply,e] at nz
  | succ l ih =>
    intro i j nz
    rw [pow_succ,Matrix.mul_apply] at nz
    obtain ⟨k,_,hit⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    have a := ih i k (left_ne_zero_of_mul hit)
    have c := step k j (right_ne_zero_of_mul hit)
    omega

theorem truncated (P : Sq I) (l : ℕ) :
    (1-P)*ladder P l = 1-P^(l+1) := by
  induction l with
  | zero => simp [ladder]
  | succ l ih =>
    have commute : (1-P)*P=P*(1-P) := by rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
    rw [ladder,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,commute,Matrix.mul_assoc,
      ih,Matrix.mul_sub,Matrix.mul_one,← pow_succ']
    abel

theorem finite_inverse (P : Sq I) (height : I → ℕ)
    (step : ∀ i j, P i j≠0 → height i<height j) (le : ∀ i, height i ≤ L) :
    (1-P)*ladder P L=1 := by
  have z : P^(L+1)=0 := by
    ext i j
    rw [Matrix.zero_apply]
    by_contra nz
    have h := rising P height step (L+1) i j nz
    have u := le j
    omega
  rw [truncated,z,sub_zero]

theorem integer_ladder (P : Sq I) (h : ∀ i j, Thin (P i j)) (l : ℕ) :
    ∀ i j, ∃ z : ℤ, ladder P l i j=(z:ℝ) := by
  induction l with
  | zero =>
    intro i j;rw [ladder,Matrix.one_apply];split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  | succ l ih =>
    intro i j
    choose w hw using fun k => (coeff_of_thin (h i k)).1
    choose v hv using fun k => ih k j
    refine ⟨(if i=j then 1 else 0)+∑ k,w k*v k,?_⟩
    rw [ladder,Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply,Int.cast_add,Int.cast_sum]
    simp only [hw,hv,Int.cast_mul]
    split <;> simp

theorem bounded_ladder (P : Sq I) (h : ∀ i j, Thin (P i j)) {r : ℕ}
    (cap : Fintype.card I ≤ r) (l : ℕ) :
    ∀ i j, |ladder P l i j| ≤ ((r:ℝ)+1)^l := by
  induction l with
  | zero =>
    intro i j;rw [ladder,Matrix.one_apply];split <;> simp
  | succ l ih =>
    intro i j
    rw [ladder,Matrix.add_apply,Matrix.mul_apply]
    have b (k : I) : |P i k*ladder P l k j| ≤ ((r:ℝ)+1)^l := by
      have u := (coeff_of_thin (h i k)).2
      rw [Nat.cast_one] at u
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) u).trans (ih _ _)
    have a : |(1 : Sq I) i j| ≤ ((r:ℝ)+1)^l := by
      have p : (1:ℝ)≤((r:ℝ)+1)^l := one_le_pow₀ (by simp)
      rw [Matrix.one_apply]
      split
      · rwa [abs_one]
      · rw [abs_zero];positivity
    refine (abs_add_le _ _).trans
      ((add_le_add a ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => b k))).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_succ']
    have le : (Fintype.card I : ℝ) ≤ r := by exact_mod_cast cap
    rw [add_mul,one_mul,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right le (by positivity)) le_rfl

theorem ladder_cost (P : Sq I) (h : ∀ i j, Thin (P i j)) {r : ℕ}
    (cap : Fintype.card I ≤ r) (l : ℕ) (i j : I) :
    Coeff ((r+1)^l) (ladder P l i j) :=
  ⟨integer_ladder P h l i j,by push_cast;exact bounded_ladder P h cap l i j⟩

end
end VerifierLift.Lattice
