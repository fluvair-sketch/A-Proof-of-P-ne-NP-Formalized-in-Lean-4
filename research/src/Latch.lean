import PageEndpoint

/-! A reversible register scanned in a fixed order. -/

namespace Latch

/-- A hit at `i` swaps `none` with `some i` and fixes every other value. -/
def gate (hit : ℕ → Bool) (i : ℕ) (x : Option ℕ) : Option ℕ :=
  if hit i then
    match x with
    | none => some i
    | some j => if j = i then none else some j
  else x

/-- Visit every slot, even after the register becomes nonempty. -/
def scan (hit : ℕ → Bool) (slots : List ℕ) (x : Option ℕ) :=
  slots.foldl (fun y i => gate hit i y) x

theorem gate_involutive (hit : ℕ → Bool) (i : ℕ) (x : Option ℕ) :
    gate hit i (gate hit i x) = x := by
  by_cases h : hit i = true
  · cases x with
    | none => simp [gate, h]
    | some j => by_cases e : j = i <;> simp [gate, h, e]
  · simp [gate, h]

theorem scan_snoc (hit : ℕ → Bool) (slots : List ℕ) (i : ℕ) (x : Option ℕ) :
    scan hit (slots ++ [i]) x = gate hit i (scan hit slots x) := by
  simp [scan, List.foldl_append]

/-- Reversing the schedule restores any input, even if slots are repeated. -/
theorem undo (hit : ℕ → Bool) (slots : List ℕ) (x : Option ℕ) :
    scan hit slots.reverse (scan hit slots x) = x := by
  induction slots generalizing x with
  | nil => rfl
  | cons i slots ih =>
    rw [List.reverse_cons, scan_snoc]
    change gate hit i (scan hit slots.reverse (scan hit slots (gate hit i x))) = x
    rw [ih, gate_involutive]

/-- A new slot cannot clear a hit stored at a strictly smaller index. -/
theorem scan_range_cases (hit : ℕ → Bool) (n : ℕ) :
    (scan hit (List.range n) none = none ∧ ∀ j < n, hit j = false) ∨
    ∃ i < n, scan hit (List.range n) none = some i ∧ hit i = true ∧
      ∀ j < i, hit j = false := by
  induction n with
  | zero => exact Or.inl ⟨rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    rw [List.range_succ, scan_snoc]
    rcases ih with ⟨hs, misses⟩ | ⟨i, hi, hs, ht, misses⟩
    · rw [hs]
      cases hn : hit n with
      | false =>
        refine Or.inl ⟨by simp [gate, hn], ?_⟩
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
        · exact misses j hj'
        · exact hn
      | true =>
        exact Or.inr ⟨n, Nat.lt_succ_self n, by simp [gate, hn], hn, misses⟩
    · refine Or.inr ⟨i, Nat.lt_succ_of_lt hi, ?_, ht, misses⟩
      rw [hs]
      simp [gate, Nat.ne_of_lt hi]

/-- The register contains exactly the first hit in the scanned range. -/
theorem first_hit (hit : ℕ → Bool) (n i : ℕ) :
    scan hit (List.range n) none = some i ↔
      i < n ∧ hit i = true ∧ ∀ j < i, hit j = false := by
  rcases scan_range_cases hit n with ⟨hs, misses⟩ | ⟨k, hk, hs, ht, misses⟩
  · rw [hs]
    constructor
    · intro h; cases h
    · rintro ⟨hi, h, _⟩
      simp [misses i hi] at h
  · rw [hs]
    constructor
    · intro h
      cases h
      exact ⟨hk, ht, misses⟩
    · rintro ⟨_, h, earlier⟩
      rcases Nat.lt_trichotomy k i with hki | hki | hik
      · simp [earlier k hki] at ht
      · exact congrArg some hki
      · simp [misses i hik] at h

theorem witness (hit : ℕ → Bool) (n i : ℕ)
    (h : scan hit (List.range n) none = some i) : i < n ∧ hit i = true := by
  obtain ⟨hi, ht, _⟩ := (first_hit hit n i).mp h
  exact ⟨hi, ht⟩

theorem detects (hit : ℕ → Bool) (n : ℕ) :
    (scan hit (List.range n) none).isSome = true ↔ ∃ i < n, hit i = true := by
  rcases scan_range_cases hit n with ⟨hs, misses⟩ | ⟨i, hi, hs, ht, _⟩
  · rw [hs]
    constructor
    · intro h; cases h
    · rintro ⟨i, hi, h⟩
      simp [misses i hi] at h
  · rw [hs]
    exact ⟨fun _ => ⟨i, hi, ht⟩, fun _ => rfl⟩

end Latch
