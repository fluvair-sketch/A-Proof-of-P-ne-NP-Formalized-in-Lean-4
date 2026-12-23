import MobiusEndpoint

namespace OddTrace

variable {X : Type}

def run (J : Bool → X → X) (x : X) (w : List Bool) :=
  w.foldl (fun z a => J a z) x

private theorem run_cons (J : Bool → X → X) (x : X) (a : Bool) (w : List Bool) :
    run J x (a :: w) = run J (J a x) w := rfl

private theorem run_snoc (J : Bool → X → X) (x : X) (w : List Bool) (b : Bool) :
    run J x (w ++ [b]) = J b (run J x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (J a x)

private theorem split_last (w : List Bool) (a : Bool) :
    ∃ v : List Bool, ∃ b : Bool, a :: w = v ++ [b] := by
  induction w generalizing a with
  | nil => exact ⟨[], a, rfl⟩
  | cons d w ih =>
    obtain ⟨v, b, h⟩ := ih d
    exact ⟨a :: v, b, congrArg (List.cons a) h⟩

private theorem other_color {a d b : Bool} (h : a ≠ d) : d = b ↔ ¬ (a = b) := by
  cases a <;> cases d <;> cases b <;> simp_all

-- The endpoint colors rule out alternation. Scan for an equal adjacent pair
-- and cancel it, leaving a word as long as the original interior.
private theorem shorten (J : Bool → X → X) (inv : ∀ a x, J a (J a x) = x)
    (b : Bool) (w : List Bool) (x : X) (a : Bool) (h : a = b ↔ w.length % 2 = 0) :
    ∃ v : List Bool, v.length = w.length ∧ J b (run J (J a x) w) = run J x v := by
  induction w generalizing x a with
  | nil =>
    have hab := h.mpr rfl
    subst a
    exact ⟨[], rfl, inv b x⟩
  | cons d w ih =>
    by_cases e : a = d
    · subst d
      refine ⟨w ++ [b], by simp, ?_⟩
      rw [run_cons, inv, run_snoc]
    · have hd : d = b ↔ w.length % 2 = 0 := by
        rw [other_color e, h, List.length_cons]
        omega
      obtain ⟨v, hv, he⟩ := ih (J a x) d hd
      exact ⟨a :: v, by simp [hv], he⟩

-- Matching endpoints contribute one letter to the common trace.
-- Mismatched endpoints allow cancellation without extending the trace.
private theorem odd_conjugacy (J : Bool → X → X) (inv : ∀ a x, J a (J a x) = x)
    (n : Nat) (x : X) (w : List Bool) (hn : w.length ≤ n) (h : w.length % 2 = 1) :
    ∃ t : List Bool, t.length ≤ w.length ∧
      ∃ b : Bool, run J (run J x w) t = J b (run J x t) := by
  induction n generalizing x w with
  | zero => omega
  | succ n ih =>
    cases w with
    | nil => simp at h
    | cons a w =>
      cases w with
      | nil => exact ⟨[], Nat.zero_le _, a, rfl⟩
      | cons d w =>
        obtain ⟨v, b, hv⟩ := split_last w d
        rw [hv] at hn h ⊢
        have len : (a :: (v ++ [b])).length = v.length + 2 := by simp
        rw [len] at hn h ⊢
        have odd : v.length % 2 = 1 := by omega
        by_cases e : a = b
        · subst b
          obtain ⟨t, ht, k, hk⟩ := ih (J a x) v (by omega) odd
          refine ⟨a :: t, by rw [List.length_cons]; omega, k, ?_⟩
          simpa only [run_cons, run_snoc, inv] using hk
        · obtain ⟨u, hu, he⟩ := shorten J inv b v x a (by simp [e, odd])
          obtain ⟨t, ht, k, hk⟩ := ih x u (by omega) (by omega)
          refine ⟨t, by omega, k, ?_⟩
          simpa only [run_cons, run_snoc, he] using hk

theorem separates (J : Bool → X → X) (inv : ∀ a x, J a (J a x) = x)
    (c : Bool → X → Bool) (op : ∀ a x, c a (J a x) ≠ c a x)
    (x : X) (w : List Bool) (h : w.length % 2 = 1) :
    ∃ t : List Bool, t.length ≤ w.length ∧
      ∃ b : Bool, c b (run J x t) ≠ c b (run J (run J x w) t) := by
  obtain ⟨t, ht, b, hb⟩ := odd_conjugacy J inv w.length x w (Nat.le_refl _) h
  refine ⟨t, ht, b, ?_⟩
  rw [hb]
  exact Ne.symm (op b _)

end OddTrace
