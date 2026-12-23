import Recovery

/-!
# Soundness and the first loss along a policy

Starting from a packed query, a round can only extend its witness prefix.
If recovery fails at a live query, each available policy must leave the
live tree at a forced fork whose other child is still live.
-/

namespace FirstLoss

open Complexity PNP LivePairs FixedTests LiveFork Recovery
open Complexity.SAT.ThreeSAT (Witness)
open scoped Classical

private theorem append_pair (x p t : List Bool) :
    pair x p ++ t = pair x (p ++ t) :=
  List.append_assoc (delimit x) p t

/-- Iteration only appends bits, even on words that are not packed queries. -/
theorem growing (H : Language) (i : ℕ) (z : List Bool) :
    z <+: (pulse H)^[i] z := by
  induction i with
  | zero => exact List.prefix_rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      apply ih.trans
      rw [pulse]
      split
      · exact List.prefix_rfl
      · exact List.prefix_append _ _

/-- On a packed query the first component is unchanged. -/
theorem extension (H : Language) (i : ℕ) (q : Query) :
    ∃ p : List Bool, q.2 <+: p ∧ (pulse H)^[i] (packed q) = pair q.1 p := by
  obtain ⟨t, ht⟩ := growing H i (packed q)
  exact ⟨q.2 ++ t, List.prefix_append _ _, ht.symm.trans (append_pair q.1 q.2 t)⟩

private theorem live_of_done (q : Query) (h : packed q ∈ done) : yes q :=
  ⟨q.2, (mem_pairLang_pair Witness q.1 q.2).mp h, List.prefix_rfl⟩

/-- A successful recovery gives a witness extending the original prefix. -/
theorem sound (S : List Language) (n : ℕ) (q : Query) (h : packed q ∈ Win S n) :
    yes q := by
  induction n generalizing q with
  | zero => exact live_of_done q ((win_zero S _).mp h)
  | succ n ih =>
      rcases (win_succ S n _).mp h with stop | ⟨H, _, i, _, hit⟩
      · exact live_of_done q stop
      have back (r : List Bool) (pre : q.2 <+: r) (win : packed (q.1, r) ∈ Win S n) :
          yes q := by
        obtain ⟨w, hw, hr⟩ := ih (q.1, r) win
        exact ⟨w, hw, pre.trans hr⟩
      obtain ⟨p, pre, reach⟩ := extension H i q
      rw [reach] at hit
      rcases hit with win | ⟨b, win⟩
      · exact back p pre win
      · rw [append_pair] at win
        exact back (p ++ [b]) (pre.trans (List.prefix_append p [b])) win

private theorem win_of_done (S : List Language) (n : ℕ) (z : List Bool)
    (h : z ∈ done) : z ∈ Win S n := by
  cases n with
  | zero => exact (win_zero S z).mpr h
  | succ k => exact (win_succ S k z).mpr (Or.inl h)

/-- The forced fork is reached by the actual policy run. Its correct child
is live but cannot be recovered in the remaining rounds. -/
theorem trace (S : List Language) (n : ℕ) (q : Query) (live : yes q)
    (no : packed q ∉ Win S (n + 1)) (H : Language) (mem : H ∈ S) :
    ∃ (p : List Bool) (b : Bool) (i : ℕ), i ≤ q.1.length + 1 ∧
      (pulse H)^[i] (packed q) = pair q.1 p ∧ q.2 <+: p ∧
      LiveFork.Forced (q.1, p) b ∧ (decide (pair q.1 p ∈ H)) ≠ b ∧
      LivePairs.yes (q.1, p ++ [b]) ∧ FixedTests.packed (q.1, p ++ [b]) ∉ Win S n := by
  -- Neither stopping at a witness nor correcting a bit here can succeed.
  have blocked (i : ℕ) (hi : i ≤ q.1.length + 1) (p : List Bool)
      (reach : (pulse H)^[i] (packed q) = pair q.1 p) :
      pair q.1 p ∉ done ∧ ∀ b : Bool, packed (q.1, p ++ [b]) ∉ Win S n := by
    have reject : ¬ (pair q.1 p ∈ Win S n ∨ ∃ b : Bool, pair q.1 p ++ [b] ∈ Win S n) := by
      intro hit
      refine no ((win_succ S n (packed q)).mpr (Or.inr ⟨H, mem, i, ?_, ?_⟩))
      · rw [packed, pairFst_pair]
        exact hi
      · rw [reach]
        exact hit
    refine ⟨fun h => reject (Or.inl (win_of_done S n _ h)), ?_⟩
    intro b win
    apply reject
    refine Or.inr ⟨b, ?_⟩
    rw [append_pair]
    exact win
  -- Without such a fork every step stays live and increases the length.
  by_contra absent
  have walk (i : ℕ) (hi : i ≤ q.1.length + 1) :
      ∃ p : List Bool, (pulse H)^[i] (packed q) = pair q.1 p ∧
        q.2 <+: p ∧ yes (q.1, p) ∧ i ≤ p.length := by
    induction i with
    | zero => exact ⟨q.2, rfl, List.prefix_rfl, live, Nat.zero_le _⟩
    | succ i ih =>
        have hi' := (Nat.le_succ i).trans hi
        obtain ⟨p, reach, pre, alive, len⟩ := ih hi'
        obtain ⟨unfinished, lost⟩ := blocked i hi' p reach
        let a := decide (pair q.1 p ∈ H)
        have keep : yes (child (q.1, p) a) := by
          by_contra dead
          have hw : ¬ Witness q.1 p := mt (mem_pairLang_pair Witness q.1 p).mpr unfinished
          have forced := Branches.missing alive hw dead
          exact absent ⟨p, !a, i, hi', reach, pre, forced,
            (by decide : ∀ j : Bool, j ≠ (!j)) a, (forced.2 (!a)).mpr rfl, lost (!a)⟩
        refine ⟨p ++ [a], ?_, pre.trans (List.prefix_append p [a]), keep, ?_⟩
        · rw [Function.iterate_succ_apply', reach, pulse, ite_eq_right unfinished]
          exact append_pair q.1 p [a]
        · rw [List.length_append]
          exact Nat.succ_le_succ len
  -- At the witness length bound a live prefix must itself be a witness.
  obtain ⟨p, reach, _, alive, len⟩ := walk (q.1.length + 1) le_rfl
  apply (blocked _ le_rfl p reach).1
  apply (mem_pairLang_pair Witness q.1 p).mpr
  change PNP.PrefixLanguage.Live q.1 p at alive
  obtain ⟨w, hw, t, rfl⟩ := alive
  have bound := SAT.ThreeSAT.witness_length_le q.1 (p ++ t) hw
  rw [List.length_append] at bound
  have empty : t = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [empty] using hw

/-- Forget the time and the run equation, retaining the losing fork. -/
theorem loss (S : List Language) (n : ℕ) (q : Query) (live : yes q)
    (no : packed q ∉ Win S (n + 1)) (H : Language) (mem : H ∈ S) :
    ∃ (p : List Bool) (b : Bool), q.2 <+: p ∧ LiveFork.Forced (q.1, p) b ∧
      (decide (pair q.1 p ∈ H)) ≠ b ∧ LivePairs.yes (q.1, p ++ [b]) ∧
      FixedTests.packed (q.1, p ++ [b]) ∉ Win S n := by
  obtain ⟨p, b, _, _, _, result⟩ := trace S n q live no H mem
  exact ⟨p, b, result⟩

end FirstLoss
