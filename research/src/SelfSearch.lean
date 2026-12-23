import AskGate

/-!
# Finite search with a fixed counterexample query

Every call tests a bypass against the original relation. The trace stores
only calls returning an input; a successful final call is counted separately.
The bound is on calls, not on the time needed to make a call or fit the rows.
-/
namespace GateSelf.Site

variable {n o k : ℕ} (s : Site n o k) (R : Vec n → Vec o → Prop)

/-- A single query procedure, including the meaning of a negative answer. -/
structure FailureQuery where
  ask : Wire k → Option (Vec n)
  sound : ∀ a x, ask a = some x → s.Fails R a x
  clear : ∀ a, ask a = none → ∀ x, ¬ s.Fails R a x

/-- A specification-level implementation for an arbitrary relation. -/
noncomputable def classicalQuery : s.FailureQuery R := by
  classical
  refine
    { ask := fun a => if h : ∃ x, s.Fails R a x then some h.choose else none
      sound := ?_
      clear := ?_ }
  · intro a x hx
    by_cases h : ∃ y, s.Fails R a y
    · have eq : some h.choose = some x := by simpa only [dite_eq_left h] using hx
      rw [← Option.some.inj eq]
      exact h.choose_spec
    · simp [h] at hx
  · intro a ha x hx
    have h : ∃ y, s.Fails R a y := ⟨x, hx⟩
    simp [h] at ha

def MatchesRows {m : ℕ} (x : Fin m → Vec n) (b : Wire k) : Prop :=
  ∀ i, Wire.eval b (s.pre.run (x i)) = s.product (x i)

/-- Each candidate fits all strictly earlier answers of this very same `q`. -/
structure QueryTrace (q : s.FailureQuery R) (m : ℕ) where
  candidate : Fin m → Wire k
  row : Fin m → Vec n
  old : ∀ i j, j < i → Wire.eval (candidate i) (s.pre.run (row j)) = s.product (row j)
  returned : ∀ i, q.ask (candidate i) = some (row i)

namespace QueryTrace
variable {s R} {q : s.FailureQuery R} {m : ℕ} (t : s.QueryTrace R q m)

theorem bad (i : Fin m) : s.Fails R (t.candidate i) (t.row i) :=
  q.sound _ _ (t.returned i)

include t in
theorem bound (ok : Net.Solves R s.original) : m ≤ k + 2 :=
  s.failures_bound R ok t.candidate t.row t.old t.bad

/-- Only when a fit is available do we reserve a call for testing it. -/
theorem final_bound (ok : Net.Solves R s.original) (b : Wire k)
    (hb : s.MatchesRows t.row b) : m + 1 ≤ k + 2 := by
  have h := QueryBound.queries_le_card_add_one_of_fit s.prior s.product
    t.candidate t.row t.old (fun i => ((s.failure_iff R ok _ _).mp (t.bad i)).2) ⟨b, hb⟩
  rw [Fintype.card_fin] at h
  exact h

/-- Append the newly returned answer without changing any previous round. -/
def extend (b : Wire k) (x : Vec n) (hb : s.MatchesRows t.row b)
    (hx : q.ask b = some x) : s.QueryTrace R q (m + 1) where
  candidate i := if h : i.val < m then t.candidate ⟨i.val, h⟩ else b
  row i := if h : i.val < m then t.row ⟨i.val, h⟩ else x
  old := by
    intro i j hji
    have hj : j.val < m := by omega
    by_cases hi : i.val < m
    · simpa only [dite_eq_left hi, dite_eq_left hj] using t.old ⟨i.val, hi⟩ ⟨j.val, hj⟩ hji
    · simpa only [dite_eq_right hi, dite_eq_left hj] using hb ⟨j.val, hj⟩
  returned := by
    intro i
    by_cases hi : i.val < m
    · simpa only [dite_eq_left hi] using t.returned ⟨i.val, hi⟩
    · simpa only [dite_eq_right hi] using hx

end QueryTrace

/-- The successful wire or the incompatible table, including its provenance. -/
inductive SearchResult (q : s.FailureQuery R) where
  | success {m : ℕ} (t : s.QueryTrace R q m) (b : Wire k)
      (fit : s.MatchesRows t.row b) (answer : q.ask b = none)
      (solves : Net.Solves R (s.bypass b)) (calls : m + 1 ≤ k + 2)
  | stuck {m : ℕ} (t : s.QueryTrace R q m)
      (inconsistent : ¬ ∃ b, s.MatchesRows t.row b)
      (essential : ¬ s.Replaceable R) (calls : m ≤ k + 2)

/-- Search by induction on remaining fuel. The extra unit lets us inspect the
last table for inconsistency without requiring another query. -/
noncomputable def selfSearch (ok : Net.Solves R s.original) (q : s.FailureQuery R) :
    s.SearchResult R q := by
  classical
  have loop : ∀ fuel m : ℕ, k + 2 < m + fuel → s.QueryTrace R q m → s.SearchResult R q := by
    intro fuel
    induction fuel with
    | zero =>
      intro m h t
      have bd := t.bound ok
      exact False.elim (by omega)
    | succ fuel ih =>
      intro m h t
      refine if fit : ∃ b, s.MatchesRows t.row b then ?_ else ?_
      · let b := fit.choose
        have hb : s.MatchesRows t.row b := fit.choose_spec
        cases hx : q.ask b with
        | some x => exact ih (m + 1) (by omega) (t.extend b x hb hx)
        | none =>
          refine .success t b hb hx ?_ (t.final_bound ok b hb)
          intro x w hw
          by_contra bad
          exact q.clear b hx x ⟨w, hw, bad⟩
      · refine .stuck t fit ?_ (t.bound ok)
        rintro ⟨b, hb⟩
        apply fit
        refine ⟨b, fun i => (s.bypass_iff R ok b).mp hb (t.row i) ?_⟩
        exact ((s.failure_iff R ok _ _).mp (t.bad i)).1
  exact loop (k + 3) 0 (by omega)
    { candidate := Fin.elim0
      row := Fin.elim0
      old := fun i => Fin.elim0 i
      returned := fun i => Fin.elim0 i }

/-- A bounded transcript and its terminal condition, for any fixed query. -/
theorem self_search (ok : Net.Solves R s.original) (q : s.FailureQuery R) :
    ∃ m, ∃ t : s.QueryTrace R q m, m ≤ k + 2 ∧
      ((∃ b, s.MatchesRows t.row b ∧ q.ask b = none ∧
        Net.Solves R (s.bypass b) ∧ m + 1 ≤ k + 2) ∨
       (¬ ∃ b, s.MatchesRows t.row b) ∧ ¬ s.Replaceable R) := by
  cases s.selfSearch R ok q with
  | success t b hb hx hs bd => exact ⟨_, t, t.bound ok, Or.inl ⟨b, hb, hx, hs, bd⟩⟩
  | stuck t hf he bd => exact ⟨_, t, bd, Or.inr ⟨hf, he⟩⟩

end GateSelf.Site
