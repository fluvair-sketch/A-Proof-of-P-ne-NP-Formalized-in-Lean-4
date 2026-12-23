import MobiusEndpoint

/-!
# Bisection without monotonicity

Only the endpoint values of the current interval need to disagree. If the
midpoint agrees with the left endpoint, it disagrees with the right one.
-/

namespace Bisect

/-- Return the left index of a change, stopping at an adjacent pair or when
    the budget runs out. No claim is made that this is the first change. -/
def locate (D : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | d + 1 =>
    if hi - lo ≤ 1 then lo
    else
      let m := (lo + hi) / 2
      if D lo ≠ D m then locate D lo m d else locate D m hi d

/-- With sufficient budget, `locate` finds an adjacent disagreement. -/
theorem finds (D : ℕ → Bool) (lo hi d : ℕ) (lt : lo < hi)
    (size : hi - lo ≤ 2 ^ d) (e : D lo ≠ D hi) :
    lo ≤ locate D lo hi d ∧ locate D lo hi d < hi ∧
      D (locate D lo hi d) ≠ D (locate D lo hi d + 1) := by
  induction d generalizing lo hi with
  | zero =>
    rw [Nat.pow_zero] at size
    rw [locate]
    refine ⟨Nat.le_refl _, lt, ?_⟩
    rwa [show lo + 1 = hi by omega]
  | succ d ih =>
    by_cases short : hi - lo ≤ 1
    · rw [locate, ite_eq_left short]
      refine ⟨Nat.le_refl _, lt, ?_⟩
      rwa [show lo + 1 = hi by omega]
    · rw [Nat.pow_succ] at size
      have left : lo < (lo + hi) / 2 := by omega
      have right : (lo + hi) / 2 < hi := by omega
      by_cases diff : D lo ≠ D ((lo + hi) / 2)
      · simp only [locate, ite_eq_right short, ite_eq_left diff]
        obtain ⟨a, b, c⟩ := ih lo _ left (by omega) diff
        exact ⟨a, Nat.lt_trans b right, c⟩
      · simp only [locate, ite_eq_right short, ite_eq_right diff]
        have other : D ((lo + hi) / 2) ≠ D hi :=
          fun h => diff (fun h' => e (h'.trans h))
        obtain ⟨a, b, c⟩ := ih _ hi right (by omega) other
        exact ⟨Nat.le_trans (Nat.le_of_lt left) a, b, c⟩

/-- An adaptive decision tree. Branches are built only as answers arrive. -/
inductive Tree where
  | answer (i : ℕ)
  | query (i : ℕ) (branch : Bool → Tree)

/-- Run a tree, returning the index and the number of oracle calls. -/
def Tree.run (D : ℕ → Bool) : Tree → ℕ × ℕ
  | .answer i => (i, 0)
  | .query i branch =>
    let r := Tree.run D (branch (D i))
    (r.1, r.2 + 1)

/-- Given the left endpoint value `v`, only the midpoint needs to be read.
    The right endpoint value is not needed to choose a branch. -/
def cached (v : Bool) (lo hi : ℕ) : ℕ → Tree
  | 0 => .answer lo
  | d + 1 =>
    if hi - lo ≤ 1 then .answer lo
    else
      let m := (lo + hi) / 2
      .query m fun w =>
        if v ≠ w then cached v lo m d else cached w m hi d

/-- Supplying `D lo` from the endpoint cache reproduces `locate` with at
    most `d` further oracle calls, even when the budget is insufficient. -/
theorem cached_spec (D : ℕ → Bool) (lo hi d : ℕ) :
    ∃ q ≤ d, (cached (D lo) lo hi d).run D = (locate D lo hi d, q) := by
  induction d generalizing lo hi with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ d ih =>
    by_cases short : hi - lo ≤ 1
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [cached, locate, ite_eq_left short, Tree.run]
    · by_cases diff : D lo ≠ D ((lo + hi) / 2)
      · obtain ⟨q, hq, run⟩ := ih lo ((lo + hi) / 2)
        refine ⟨q + 1, Nat.succ_le_succ hq, ?_⟩
        simp only [cached, locate, ite_eq_right short, Tree.run, ite_eq_left diff, run]
      · obtain ⟨q, hq, run⟩ := ih ((lo + hi) / 2) hi
        refine ⟨q + 1, Nat.succ_le_succ hq, ?_⟩
        simp only [cached, locate, ite_eq_right short, Tree.run, ite_eq_right diff, run]

end Bisect
