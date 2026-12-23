import CrossEndpoint

/-! # A forced word on an exact 3CNF

Clause `i` repeats the literal for bit `i` three times. The last clause
requires a positive bit, so the verifier's default `false` cannot stand in
for a missing suffix, even if the requested word ends in zeros.
-/

namespace ForcedWord
open LivePairs LiveFork Complexity.SAT

def pin (i : Nat) (b : Bool) : Clause := [⟨b, i⟩, ⟨b, i⟩, ⟨b, i⟩]

def clauses (i : Nat) : List Bool → CNF
  | [] => [pin i true]
  | b :: s => pin i b :: clauses (i + 1) s

def board (s : List Bool) : List Bool := CNF.encode (clauses 0 s)

theorem clauses_is3CNF (i : Nat) (s : List Bool) : (clauses i s).Is3CNF := by
  induction s generalizing i with
  | nil =>
    intro c hc
    rw [clauses, List.mem_singleton] at hc
    subst c
    rfl
  | cons b s ih =>
    intro c hc
    rw [clauses, List.mem_cons] at hc
    rcases hc with rfl | hc
    · rfl
    · exact ih (i + 1) c hc

private theorem eval_pin (w : List Bool) (i : Nat) (b : Bool) :
    Clause.eval w (pin i b) = true ↔ b = ((w.drop i)[0]?).getD false := by
  simp only [pin, Clause.eval, List.any_cons, List.any_nil, Lit.eval,
    Assignment.get, List.getElem?_drop, Nat.add_zero]
  cases (w[i]?).getD false <;> cases b <;> decide

/-- The evaluator sees precisely the prescribed prefix at offset `i`. -/
theorem eval_clauses (i : Nat) (s w : List Bool) :
    CNF.eval w (clauses i s) = true ↔ s ++ [true] <+: w.drop i := by
  induction s generalizing i with
  | nil =>
    rw [clauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true, eval_pin]
    cases w.drop i <;> simp [List.cons_prefix_cons]
  | cons b s ih =>
    rw [clauses, CNF.eval_cons, Bool.and_eq_true, eval_pin, ih, ← List.drop_drop]
    cases w.drop i <;> simp [List.cons_prefix_cons]

private theorem length_bound (i : Nat) (s : List Bool) :
    s.length ≤ (CNF.encode (clauses i s)).length := by
  induction s generalizing i with
  | nil => exact Nat.zero_le _
  | cons b s ih =>
    have h := ih (i + 1)
    rw [clauses, CNF.encode_cons]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem truth (s : List Bool) : Complexity.SAT.ThreeSAT.Witness (board s) (s ++ [true]) := by
  refine ⟨⟨clauses 0 s, rfl, ?_, ?_⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (clauses_is3CNF 0 s)⟩
  · rw [List.length_append]
    exact Nat.succ_le_succ (length_bound 0 s)
  · rw [eval_clauses, List.drop_zero]

theorem only (s w : List Bool) (h : Complexity.SAT.ThreeSAT.Witness (board s) w) :
    s ++ [true] <+: w := by
  obtain ⟨f, hf, _, he⟩ := h.1
  have eq : clauses 0 s = f := CNF.encode_injective hf
  subst f
  rw [eval_clauses, List.drop_zero] at he
  exact he

/-- Every proper prefix has exactly one live child and is not itself a witness. -/
theorem force_all (s p : List Bool) (b : Bool) (h : p ++ [b] <+: s ++ [true]) :
    LiveFork.Forced (board s, p) b := by
  refine ⟨?_, ?_⟩
  · intro hw
    have bad := (h.trans (only s p hw)).length_le
    simp at bad
  · intro i
    constructor
    · rintro ⟨w, hw, t, ht⟩
      change (p ++ [i]) ++ t = w at ht
      obtain ⟨u, hu⟩ := h.trans (only s w hw)
      have eq := List.append_inj_left (ht.trans hu.symm) (by simp)
      simpa using eq
    · rintro rfl
      exact ⟨_, truth s, h⟩

theorem force (s p : List Bool) (b : Bool) (h : p ++ [b] <+: s) :
    LiveFork.Forced (board s, p) b :=
  force_all s p b (h.trans (List.prefix_append s [true]))

theorem force_tail (s : List Bool) : LiveFork.Forced (board s, s) true :=
  force_all s s true List.prefix_rfl

end ForcedWord
