import RectangleCount

/-! # Simultaneous exclusion on a forced transcript rectangle

The test may impose arbitrary extra conditions on the rest of the sheet.
Only the necessary output match is used. This is not a bound for general
joint preprocessing. -/
namespace AllNo
open GateSelf RectangleCount Finset
open scoped Classical
noncomputable section
variable {n r : ℕ} {I : Type}

theorem list_bound (A : Finset (L n)) (B : Finset (R n r))
    (s : Finset I) (f : I → L n → Vec r) (g : I → R n r → Vec r)
    (cover : ∀ u ∈ A, ∀ v ∈ B, ∃ i ∈ s, Sliding.block u v = f i u + g i v) :
    area A B ≤ ∑ i ∈ s, RectangleCount.count A B (f i) (g i) := by
  let a := fun (i : I) (u : L n) (v : R n r) =>
    if Sliding.block u v = f i u + g i v then (1 : ℚ) else 0
  calc
    _ = ∑ _u ∈ A, ∑ _v ∈ B, (1 : ℚ) := by simp [area]
    _ ≤ ∑ u ∈ A, ∑ v ∈ B, ∑ i ∈ s, a i u v := by
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
      obtain ⟨i,hi,eq⟩ := cover _ hu _ hv
      have h : a i u v = 1 := ite_eq_left eq
      rw [← h]
      exact Finset.single_le_sum (f:=fun j => a j u v) (fun j _ => by unfold a;split <;> norm_num) hi
    _ = _ := by
      rw [Finset.sum_comm_cycle]
      unfold RectangleCount.count mass
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => by by_cases h : Sliding.block u v = f i u + g i v <;> simp [a,h]

/-- One pair avoids the whole list, not a different pair for every trial. -/
theorem simultaneous (A : Finset (L n)) (B : Finset (R n r))
    (s : Finset I) (f : I → L n → Vec r) (g : I → R n r → Vec r)
    (t : ℚ) (pos : 0 ≤ t) (large : area A B * Fintype.card (R n r) ≤ t^2)
    (gap : (s.card : ℚ)*(area A B + ((Fintype.card (Vec r) : ℚ)-1)*t) <
      (Fintype.card (Vec r) : ℚ)*area A B) :
    ∃ u ∈ A, ∃ v ∈ B, ∀ i ∈ s, Sliding.block u v ≠ f i u + g i v := by
  by_contra! all
  have h := list_bound A B s f g all
  apply (not_le.mpr gap)
  let q := (Fintype.card (Vec r) : ℚ)
  calc
    _ ≤ q * ∑ i ∈ s, RectangleCount.count A B (f i) (g i) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ ≤ ∑ _i ∈ s, (area A B + (q-1)*t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hh := (abs_le.mp (bound A B (f i) (g i) t pos large)).2
      unfold q;linarith
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul];rfl

def answers (test : ℕ → List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | k+1 => test k (answers test k) :: answers test k

/-- On an avoiding pair the counterfactual all-no transcript is real.
Answers are stored newest first. Arbitrary off-spine adaptivity is allowed. -/
theorem path (test : ℕ → List Bool → Bool) (m : ℕ) (z : Vec r) (guess : ℕ → Vec r)
    (honest : ∀ j < m, test j (List.replicate j false) = true → z=guess j)
    (avoids : ∀ j < m, z≠guess j) : answers test m = List.replicate m false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : test m (List.replicate m false)=false := Bool.eq_false_iff.mpr
      (fun h => avoids m (by omega) (honest m (by omega) h))
    rw [answers,ih (fun j h => honest j (by omega)) (fun j h => avoids j (by omega)),e]
    rfl
end
end AllNo
