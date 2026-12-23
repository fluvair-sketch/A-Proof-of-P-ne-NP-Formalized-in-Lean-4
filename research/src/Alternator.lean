import OrbitContact

/-! # Toggling against a bounded causal alphabet

Labels of provisional controls can contain the reports for BOTH possible
next moves. The only hypothesis is causality: at time i the label may
depend on the already chosen prefix, but not on the next bit. The label
function may be different for every horizon. It need not be computable.
-/
namespace Alternator
variable {C : Type} [DecidableEq C]

structure Play (C : Type) where
  history : List Bool
  count : C → ℕ

variable (label : List Bool → C)

def play : ℕ → Play C
  | 0 => ⟨[],fun _ => 0⟩
  | t+1 =>
    let prev := play t
    let a := label prev.history
    ⟨prev.history ++ [decide (prev.count a%2=1)],
      fun c => prev.count c + if a=c then 1 else 0⟩

theorem length (n : ℕ) : (play label n).history.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [play,ih]

theorem kept {i n : ℕ} (le : i ≤ n) :
    (play label i).history <+: (play label n).history := by
  induction le with
  | refl => exact List.prefix_rfl
  | step h ih => exact ih.trans (List.prefix_append _ _)

theorem register (t : ℕ) (c : C) : (play label (t+1)).count c =
    (play label t).count c + if label (play label t).history = c then 1 else 0 := rfl

theorem total [Fintype C] (n : ℕ) : ∑ c, (play label n).count c = n := by
  induction n with
  | zero => simp [play]
  | succ n ih =>
    simp_rw [register]
    rw [Finset.sum_add_distrib,ih];simp

theorem monotone (c : C) : Monotone (fun i => (play label i).count c) := by
  apply monotone_nat_of_le_succ
  intro n
  exact Nat.le_add_right _ _

theorem visit (n : ℕ) (c : C) (k : ℕ) (h : k < (play label n).count c) :
    ∃ i < n, label (play label i).history = c ∧ (play label i).count c = k := by
  induction n with
  | zero => change k < 0 at h;omega
  | succ n ih =>
    by_cases prev : k < (play label n).count c
    · obtain ⟨i,lt,e⟩ := ih prev
      exact ⟨i,by omega,e⟩
    · rw [register] at h
      split at h
      next e => exact ⟨n,by omega,e,by omega⟩
      next => omega

/-- A single final word works for all marked times. The times are in
strict chronological order, not extracted from separate plays. -/
theorem ribbon [Fintype C] (n m : ℕ) (large : Fintype.card C * m < n) :
    ∃ w : List Bool, w.length = n ∧ ∃ c : C, ∃ time : Fin (m+1) → ℕ,
    StrictMono time ∧ ∀ a, time a < n ∧ label (w.take (time a)) = c ∧
      w.take (time a) ++ [decide (a.val%2=1)] <+: w := by
  have big : ∃ c, m < (play label n).count c := by
    by_contra! no
    have e := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => no c)
    rw [total,Finset.sum_const,Finset.card_univ,smul_eq_mul] at e
    omega
  obtain ⟨c,hc⟩ := big
  choose t ht same found using fun a : Fin (m+1) => visit label n c a.val (by omega)
  refine ⟨_,length label n,c,t,?_,?_⟩
  · intro a b lt
    by_contra! bad
    have e : (play label (t b)).count c ≤ (play label (t a)).count c := monotone label c bad
    rw [found,found] at e
    exact Nat.not_le_of_lt lt e
  · intro a
    have pre := List.prefix_iff_eq_take.mp (kept label (ht a).le)
    rw [length] at pre
    rw [← pre]
    refine ⟨ht a,same a,?_⟩
    have next := kept label (show t a+1 ≤ n from ht a)
    simp only [play,same,found] at next
    exact next
end Alternator
