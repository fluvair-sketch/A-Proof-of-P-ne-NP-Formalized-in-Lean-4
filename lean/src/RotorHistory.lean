import Difficulty

/-!
# Matching two complete rotor histories

The initial prefixes differ in length by one. Matching the first new names
forces the digits 2 and 1, making the lengths equal. From then on, equal
lengths put both choices strictly below the next modulus, so the next name
recovers the choice without any wraparound.
-/
namespace RotorHistory
open LivePairs LiveFork
open ThreeWay (row root)

def digit : Bool → ℕ
  | false => 1
  | true => 2

def run (q : Query) (u : ℕ → Bool) : ℕ → Query
  | 0 => q
  | i+1 => Braided.move (3^i) (digit (u i)) (run q u i)

def good (u v : ℕ → Bool) : Prop :=
  ∀ i, Braided.name (3^i) (run (row []) u i) =
    Braided.name (3^i) (run (row [false]) v i)

private theorem digit_le (b : Bool) : digit b ≤ 2 := by
  cases b <;> decide

theorem left_start : row [] ∈ Braided.space 1 :=
  ⟨root, [], one_dvd _, by decide, ⟨root, rfl⟩, rfl⟩

theorem right_start : row [false] ∈ Braided.space 1 :=
  ⟨root, [false], one_dvd _, by decide, ⟨[true, false], rfl⟩, rfl⟩

/-- Every control sequence stays in the prescribed spaces and preserves the payload. -/
theorem run_valid {q : Query} (hq : q ∈ Braided.space 1) (u : ℕ → Bool) (i : ℕ) :
    run q u i ∈ Braided.space (3^i) ∧ ∀ b, Forced q b → Forced (run q u i) b := by
  induction i with
  | zero => exact ⟨hq, fun _ h => h⟩
  | succ i ih =>
    rw [run, Nat.pow_succ, Nat.mul_comm (3^i) 3]
    have next := Braided.valid ih.1 (digit_le (u i))
    exact ⟨next.1, fun b h => next.2 b (ih.2 b h)⟩

/-- The actual histories keep opposite forced directions, even without matching names. -/
theorem forced (u v : ℕ → Bool) (i : ℕ) :
    Forced (run (row []) u i) false ∧ Forced (run (row [false]) v i) true :=
  ⟨(run_valid left_start u i).2 false (ForcedWord.force root [] false ⟨[true, false], rfl⟩),
   (run_valid right_start v i).2 true (ForcedWord.force root [false] true ⟨[false], rfl⟩)⟩

theorem length_succ (q : Query) (u : ℕ → Bool) (i : ℕ) :
    (run q u (i+1)).2.length = 3^i * digit (u i) + (run q u i).2.length := by
  rw [run]
  simp only [Braided.move, List.length_append, List.length_replicate]

theorem run_phase {q : Query} (hq : q ∈ Braided.space 1) (u : ℕ → Bool) (i : ℕ) :
    Braided.name (3^(i+1)) (run q u (i+1)) =
      (3^i * digit (u i) + (run q u i).2.length) % (3 * 3^i) := by
  rw [run, Nat.pow_succ, Nat.mul_comm (3^i) 3]
  exact Braided.phase (Nat.pow_pos (by decide)) (run_valid hq u i).1 (digit_le (u i))

private theorem fits {p m : ℕ} (small : p < m) (b : Bool) :
    m * digit b + p < 3 * m := by
  have := Nat.mul_le_mul_left m (digit_le b)
  omega

private theorem left_bound (u : ℕ → Bool) (i : ℕ) :
    (run (row []) u i).2.length < 3^i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    rw [length_succ, Nat.pow_succ, Nat.mul_comm (3^i) 3]
    exact fits ih _

private theorem first_choice (a b : Bool) :
    (1 * digit a + 0) % 3 = (1 * digit b + 1) % 3 → a = true ∧ b = false := by
  cases a <;> cases b <;> decide

private theorem same_choice {m p : ℕ} (small : p < m) (a b : Bool)
    (h : (m * digit a + p) % (3*m) = (m * digit b + p) % (3*m)) : a = b := by
  rw [Nat.mod_eq_of_lt (fits small a), Nat.mod_eq_of_lt (fits small b)] at h
  have e : digit a = digit b := Nat.mul_left_cancel (by omega : 0 < m) (Nat.add_right_cancel h)
  revert e
  cases a <;> cases b <;> decide

/-- After the forced first pair, a common choice keeps the lengths equal. -/
private theorem aligned (u v : ℕ → Bool) (hu : u 0 = true) (hv : v 0 = false)
    (step : ∀ i, (run (row []) u (i+1)).2.length = (run (row [false]) v (i+1)).2.length →
      u (i+1) = v (i+1)) (i : ℕ) :
    (run (row []) u (i+1)).2.length = (run (row [false]) v (i+1)).2.length := by
  induction i with
  | zero =>
    rw [length_succ, length_succ, hu, hv]
    rfl
  | succ i ih => rw [length_succ, length_succ _ v, step i ih, ih]

/-- The first controls are forced, and the rest are free but shared. -/
theorem characterization (u v : ℕ → Bool) :
    good u v ↔ u 0 = true ∧ v 0 = false ∧ ∀ i, u (i+1) = v (i+1) := by
  constructor
  · intro h
    have first := h (0+1)
    rw [run_phase left_start u 0, run_phase right_start v 0] at first
    obtain ⟨hu, hv⟩ := first_choice (u 0) (v 0) first
    have step (i : ℕ) (eq : (run (row []) u (i+1)).2.length =
        (run (row [false]) v (i+1)).2.length) : u (i+1) = v (i+1) := by
      have next := h ((i+1)+1)
      rw [run_phase left_start u (i+1), run_phase right_start v (i+1), ← eq] at next
      exact same_choice (left_bound u (i+1)) _ _ next
    exact ⟨hu, hv, fun i => step i (aligned u v hu hv step i)⟩
  · rintro ⟨hu, hv, tail⟩ i
    rw [Braided.report (Nat.pow_pos (by decide)) (run_valid left_start u i).1,
        Braided.report (Nat.pow_pos (by decide)) (run_valid right_start v i).1]
    cases i with
    | zero => simp only [Nat.pow_zero,Nat.mod_one]
    | succ i => rw [aligned u v hu hv (fun j _ => tail j) i]

/-- Fixing just the first left control suffices for a partner at every stage. -/
theorem left_tail (u : ℕ → Bool) (hu : u 0 = true) : ∃ v, good u v := by
  refine ⟨fun i => if i = 0 then false else u i, ?_⟩
  apply (characterization _ _).2
  exact ⟨hu, rfl, fun i => by simp⟩

end RotorHistory
