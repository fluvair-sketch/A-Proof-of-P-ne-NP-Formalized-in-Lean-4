import PNP.Replay

namespace GateSeries

open PNP.Replay (Slot Square)
open PNP.Determinant (Divisible Dyadic)

/-- The first `q` powers of the defect, starting with the identity. -/
noncomputable def replay {E : ℕ} (D : Square E) : ℕ → Square E
  | 0 => 0
  | n + 1 => replay D n + D ^ n

private theorem replay_mul {E : ℕ} (D : Square E) (q : ℕ) :
    replay D q * D = (replay D q - 1) + D ^ q := by
  induction q with
  | zero => simp [replay]
  | succ n ih =>
    rw [replay, add_mul, ih, pow_succ, add_sub_right_comm]

/-- Splitting the defect leaves exactly the last power in the second bill. -/
theorem identity {E : ℕ} (D A B : Square E) (q : ℕ) (h : D = 1 - (A + B)) :
    replay D q - (replay D q * D + replay D q * B) = replay D q * A ∧
    (replay D q * D + replay D q * B) - (replay D q - 1) = replay D q * B + D ^ q := by
  constructor
  · have hDB : D + B = 1 - A := by rw [h, ← sub_sub, sub_add_cancel]
    rw [← mul_add, hDB, mul_sub, mul_one, sub_sub_cancel]
  · rw [replay_mul, add_assoc, add_sub_cancel_left, add_comm]

private theorem divisible_mul {E p q : ℕ} {X Y : Square E}
    (hx : Divisible p X) (hy : Divisible q Y) : Divisible (p + q) (X * Y) := by
  intro i j
  choose x hxi using fun k => hx i k
  choose y hyj using fun k => hy k j
  refine ⟨∑ k : Slot E, x k * y k, ?_⟩
  rw [Matrix.mul_apply, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hxi k, hyj k, Int.cast_mul, pow_add, mul_mul_mul_comm]

/-- Each multiplication by an even integer matrix contributes a factor of two. -/
theorem power_div {E : ℕ} (D : Square E) (q : ℕ) (hd : Divisible 1 D) :
    Divisible q (D ^ q) := by
  induction q with
  | zero =>
    rw [pow_zero]
    intro i j
    refine ⟨if i = j then 1 else 0, ?_⟩
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ n ih =>
    rw [pow_succ]
    exact divisible_mul ih hd

/-- Replaying an integral matrix does not introduce denominators. -/
theorem preserve {E : ℕ} (D A : Square E) (q : ℕ) (hd : Divisible 1 D)
    (ha : Dyadic 0 A) : Dyadic 0 (replay D q * A) := by
  have hr : Divisible 0 (replay D q) := by
    induction q with
    | zero =>
      intro i j
      exact ⟨0, by simp [replay]⟩
    | succ n ih =>
      intro i j
      obtain ⟨x, hx⟩ := ih i j
      obtain ⟨y, hy⟩ := power_div D n hd i j
      refine ⟨x + (2 : ℤ) ^ n * y, ?_⟩
      rw [replay, Matrix.add_apply, hx, hy]
      simp
  have ha' : Divisible 0 A := by simpa [Divisible, PNP.Determinant.Dyadic] using ha
  simpa [Divisible, PNP.Determinant.Dyadic] using divisible_mul hr ha'

end GateSeries
