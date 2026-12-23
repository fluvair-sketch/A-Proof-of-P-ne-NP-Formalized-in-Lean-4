import TogglePath

/-! # Alternating directions at prefixes of one color -/

namespace ColorThread
open TogglePath
open scoped Classical

/-- The table remembers the last bit at each color. Choose the next bit from
    the current prefix and table before constructing the rest of the path. -/
private theorem recordSteps {I : Type} (g : List Bool → I) (p : List Bool) (d : I → Bool)
    (n : ℕ) : ∃ (s : List Bool) (l : List (Event I)),
      p <+: s ∧ s.length = p.length + n ∧ l.length = n ∧ Valid d l ∧
      ∀ e ∈ l, p.length ≤ e.pos ∧ e.pos < s.length ∧
        e.name = g (s.take e.pos) ∧ s.take e.pos ++ [e.bit] <+: s := by
  induction n generalizing p d with
  | zero => exact ⟨p, [], List.prefix_rfl, rfl, rfl, by simp [Valid], by simp⟩
  | succ n ih =>
    let b := !(d (g p))
    let e : Event I := ⟨g p, b, p.length⟩
    have flip : d e.name ≠ e.bit := by
      change d (g p) ≠ !(d (g p))
      cases d (g p) <;> decide
    obtain ⟨s, l, step, size, len, valid, recorded⟩ :=
      ih (p ++ [b]) (Function.update d (g p) b)
    have hp : p <+: s := (List.prefix_append p [b]).trans step
    have take : s.take p.length = p := (List.prefix_iff_eq_take.mp hp).symm
    have hs : s.length = p.length + 1 + n := by simpa using size
    have later (f : Event I) (hf : f ∈ l) : p.length < f.pos := by
      simpa using (recorded f hf).1
    refine ⟨s, e :: l, hp, by omega, by rw [List.length_cons, len], ⟨flip, later, valid⟩, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with h | h
    · subst f
      change p.length ≤ p.length ∧ p.length < s.length ∧
        g p = g (s.take p.length) ∧ s.take p.length ++ [b] <+: s
      rw [take]
      exact ⟨le_rfl, by omega, rfl, step⟩
    · exact ⟨(later f h).le, (recorded f h).2⟩

/-- One more step than the total capacity of `m` visits per color suffices. -/
theorem alternate_size {I : Type} [Fintype I] (g : List Bool → I) (m : ℕ) :
    ∃ (s : List Bool) (times : Fin (m+1) → ℕ) (bits : Fin (m+1) → Bool),
      s.length = Fintype.card I * m + 1 ∧ StrictMono times ∧
      (∀ j, times j < s.length) ∧ (∀ j, s.take (times j) ++ [bits j] <+: s) ∧
      (∀ i j, g (s.take (times i)) = g (s.take (times j))) ∧
      ∀ j : Fin m, bits j.castSucc ≠ bits j.succ := by
  obtain ⟨s, l, _, size, len, valid, recorded⟩ :=
    recordSteps g [] (fun _ => false) (Fintype.card I * m + 1)
  have long : (Finset.univ : Finset I).card * m < l.length := by
    simpa only [Finset.card_univ, len] using Nat.lt_succ_self (Fintype.card I * m)
  obtain ⟨a, u, mem, same, increasing, changes⟩ :=
    TogglePath.extract Finset.univ m _ l valid (fun _ _ => Finset.mem_univ _) long
  have facts (i : Fin (m+1)) := recorded (u i) (mem i)
  have color (i : Fin (m+1)) : g (s.take (u i).pos) = a :=
    (facts i).2.2.1.symm.trans (same i)
  exact ⟨s, fun i => (u i).pos, fun i => (u i).bit, by simpa using size,
    increasing, fun i => (facts i).2.1, fun i => (facts i).2.2.2,
    fun i j => (color i).trans (color j).symm, changes⟩

/-- Arbitrarily many nested prefixes of one color can have alternating next bits. -/
theorem alternate {I : Type} [Fintype I] (g : List Bool → I) (m : ℕ) :
    ∃ (s : List Bool) (times : Fin (m+1) → ℕ) (bits : Fin (m+1) → Bool),
      StrictMono times ∧ (∀ j, times j < s.length) ∧
      (∀ j, s.take (times j) ++ [bits j] <+: s) ∧
      (∀ i j, g (s.take (times i)) = g (s.take (times j))) ∧
      ∀ j : Fin m, bits j.castSucc ≠ bits j.succ := by
  obtain ⟨s, times, bits, _, h⟩ := alternate_size g m
  exact ⟨s, times, bits, h⟩

end ColorThread
