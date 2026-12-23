import Calibration

/-! # Exact transition support and the reciprocal construction

Only a selected subset of successful shutters need be used. On a live
tape every chosen transition pattern starting at 0 and ending at 1 is
realizable if its changes occur at actual hits. On an empty tape no change
is allowed. The construction requires no first or last hit computation.
-/
namespace Template
open Shutters Shutters.Node Calibration

def value (p s a u : Bool) := (p && u) ^^ (a && s)

def paint (p : Bool) (D : ℕ → Bool) : Ink
  | .start u => p && u
  | .stop u => p && u
  | .port i a u => !value p (D i) a u
  | .gap i a u => value p (D (i+1)) a u

theorem begins (p : Bool) (D : ℕ → Bool) : opening (paint p D) = p := by
  cases p <;> rfl

theorem records (p : Bool) (D : ℕ → Bool) : drift (paint p D) = D := by
  funext i
  simp [drift,paint,value]

theorem law {N : ℕ} {hit D : ℕ → Bool} {p : Bool}
    (start0 : D 0 = false) (stopN : D N = p)
    (marks : ∀ i < N, hit i = true → p = true)
    (still : ∀ i < N, hit i = false → D i = D (i+1)) :
    Correct N hit (paint p D) := by
  intro node good b
  cases node with
  | start u => simp [Shutters.flip,paint,value,start0]
  | stop u => cases p <;> cases b <;> cases u <;> simp [Shutters.flip,paint,value,stopN]
  | port i a u =>
    change i ≤ N at good
    by_cases e : b = a
    · subst b
      by_cases top : i = N
      · subst i; cases p <;> cases a <;> cases u <;> simp [Shutters.flip,paint,value,stopN]
      · have h : i < N := by omega
        cases m : hit i
        · simp [Shutters.flip,paint,value,m,top,still i h m]
        · have ep := marks i h m
          rw [ep]
          cases u <;> cases a <;> simp [Shutters.flip,m,top,paint,value]
    · cases i <;> simp [Shutters.flip,e,paint,value,start0]
  | gap i a u =>
    change i < N at good
    by_cases e : b = a
    · subst b
      cases m : hit i
      · simp [Shutters.flip,paint,m,still i good m]
      · have ep := marks i good m
        rw [ep]
        cases u <;> cases a <;> simp [Shutters.flip,m,paint,value]
    · simp [Shutters.flip,e,paint]

/-- All and only these drift words occur. This is independent of the
unobservable freedom to complement whole connected components. -/
theorem possible (N : ℕ) (hit D : ℕ → Bool) :
    (∃ c : Ink, Correct N hit c ∧ ∀ i ≤ N, drift c i = D i) ↔
    D 0 = false ∧ (D N = true ↔ live N hit) ∧
      ∀ i < N, D i ≠ D (i+1) → hit i = true := by
  constructor
  · rintro ⟨c,h,eq⟩
    refine ⟨(eq _ (Nat.zero_le _)).symm.trans h.head,?_,?_⟩
    · rw [← eq _ le_rfl,h.tail,h.forces]
    · intro i hi diff
      exact h.jump hi (by rwa [eq _ hi.le,eq _ hi])
  · rintro ⟨l,r,jump⟩
    refine ⟨paint (D N) D, law l rfl ?_ ?_,fun i _ => congrFun (records _ _) i⟩
    · exact fun i hi yes => r.mpr ⟨i,hi,yes⟩
    · intro i hi miss
      by_contra bad
      exact Bool.false_ne_true (miss.symm.trans (jump i hi bad))

def once (j i : ℕ) := decide (j < i)

theorem one_switch {N j : ℕ} {hit : ℕ → Bool} (lt : j<N) (yes : hit j = true) :
    Correct N hit (paint true (once j)) := by
  apply law (D:=once j) (by simp [once]) (decide_eq_true lt) (fun _ _ _ => rfl)
  intro i _ miss
  have ne : i ≠ j := by intro e;subst i;exact Bool.false_ne_true (miss.symm.trans yes)
  exact decide_eq_decide.mpr (by omega : j < i ↔ j < i+1)

theorem quiet {N : ℕ} {hit : ℕ → Bool} (none : ¬ live N hit) :
    Correct N hit (paint false (fun _ => false)) :=
  law rfl rfl (fun i hi h => (none ⟨i,hi,h⟩).elim) (fun _ _ _ => rfl)

theorem always (N : ℕ) (hit : ℕ → Bool) : ∃ c, Correct N hit c := by
  by_cases a : live N hit
  · obtain ⟨j,lt,h⟩ := a
    exact ⟨_,one_switch lt h⟩
  · exact ⟨_,quiet a⟩
end Template
