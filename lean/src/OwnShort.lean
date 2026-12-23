import OwnDecoder

/-! Compare a suffix of the field to an unrestricted natural number.
The equality and order outputs share the two corresponding outputs of
the upper part of the suffix. No digit outside the suffix is needed. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section

variable {X : Type} {S : Inputs X} {C : RawCircuit} {v : X → ℕ} {w n : ℕ}

private theorem short_split (a n : ℕ) :
    a % 2^(n+1) = a%2 + 2*(a/2 % 2^n) := by
  rw [pow_succ', Nat.mod_mul]

private theorem short_pair (wf : C.TopologicallyWellFormed S.w) (f : Field S C w v)
    (h : n ≤ w) (u : ℕ) :
    ∃ D, More S C D (5*n+2) ∧
      Has S D (fun x => v x % 2^n = u) ∧ Has S D (fun x => v x % 2^n ≤ u) := by
  induction n generalizing v w u with
  | zero =>
    obtain ⟨D,d,eq⟩ := (constant S C (0 = u)).make wf
    obtain ⟨E,e,le⟩ := constant S C True D _ d
    refine ⟨E,d.trans e,(e.keep eq).change ?_,le.change ?_⟩ <;> simp [Nat.mod_one]
  | succ n ih =>
    cases w with
    | zero => omega
    | succ w =>
      obtain ⟨D,d,eq,le⟩ := ih f.half (Nat.le_of_succ_le_succ h) (u/2)
      have bit : Has S D (fun x => v x % 2 = 1) := by
        apply (d.keep (f.reads 0 (Nat.succ_pos _))).change
        simp [Digit]
      have same : Calc S D 2 (fun x => v x % 2^(n+1) = u) := by
        apply (eq.calc.and (choose bit (decide (u%2 = 1)))).adjust le_rfl
        intro x
        rw [short_split]
        by_cases odd : u%2 = 1 <;> simp [odd] <;> omega
      have order : Calc S D 3 (fun x => v x % 2^(n+1) ≤ u) := by
        by_cases odd : u%2 = 1
        · apply le.calc.adjust (by decide)
          intro x
          rw [short_split]
          omega
        apply (le.calc.and (eq.calc.imp bit.calc.neg)).adjust le_rfl
        intro x
        rw [short_split]
        omega
      obtain ⟨E,e,a⟩ := same.make d.top
      obtain ⟨F,k,b⟩ := order E _ e
      exact ⟨F,((d.trans e).trans k).le (by omega),k.keep a,b⟩

theorem low_eq (f : Field S C w v) (h : n ≤ w) (u : ℕ) :
    Calc S C (8*(n+1)) (fun x => v x % 2^n = u) := by
  intro D _ e
  obtain ⟨E,d,eq,_⟩ := short_pair e.top (f.keep e) h u
  exact ⟨E,d.le (by omega),eq⟩

theorem low_le (f : Field S C w v) (h : n ≤ w) (u : ℕ) :
    Calc S C (8*(n+1)) (fun x => v x % 2^n ≤ u) := by
  intro D _ e
  obtain ⟨E,d,_,le⟩ := short_pair e.top (f.keep e) h u
  exact ⟨E,d.le (by omega),le⟩

theorem below (f : Field S C w v) (u : ℕ) :
    Calc S C (8*(w+1)) (fun x => v x < u) := by
  cases u with
  | zero =>
    apply (constant S C False).adjust (by omega)
    simp
  | succ u =>
    apply (low_le f le_rfl u).adjust le_rfl
    intro x
    rw [Nat.mod_eq_of_lt (f.fit x)]
    omega

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.low_eq
#print axioms CoastlineQ.Own.Bus.low_le
#print axioms CoastlineQ.Own.Bus.below
