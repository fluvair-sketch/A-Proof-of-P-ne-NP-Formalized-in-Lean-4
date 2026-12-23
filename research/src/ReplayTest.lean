import PositiveTest
import Complexitylib.Classes.P.Iterate

/-! # Bounded replay of a deterministic trajectory

The query stays in the state throughout the run. A match or an oversized
successor freezes the entire state, including the unary index. Thus every
word inspected by the final test is an actual term of the trajectory.
-/

namespace ReplayTest
open Complexity

noncomputable section

private abbrev Word := List Bool

private theorem equal_pred {a b : Word → Word} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred fun z => a z = b z := by
  have hlen : ∀ z, (Cobham.eqFlag (a z) (b z)).length ≤ 1 := by
    intro z
    rcases Cobham.eqFlag_flag (a z) (b z) with h | h <;> simp [h]
  exact (FPPred.of_bounded_key (eqFlagFn_mem_FP ha hb) hlen (fun s => s = [true])).of_iff
    fun z => Cobham.eqFlag_eq_true_iff (a z) (b z)

private def state (x : ℕ → Word) (y : Word) (i : ℕ) : Word :=
  pair y (pair (List.replicate i true) (x i))

private def advance (f : Word → Word) (s : Word) : Word :=
  let y := pairFst s
  let z := pairSnd s
  if y ≠ pairSnd z ∧ (f z).length ≤ y.length then
    pair y (pair (List.replicate ((pairFst z).length + 1) true) (f z))
  else s

private theorem advance_fp {f : Word → Word} (hf : f ∈ FP) : advance f ∈ FP := by
  have idx := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have cur := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have nxt := mem_FP_comp pairSnd_mem_FP hf
  have fresh := (equal_pred pairFst_mem_FP cur).not
  have fits := FPPred.le (UnaryFn.length nxt) (UnaryFn.length pairFst_mem_FP)
  have tick := ((UnaryFn.length idx).add (UnaryFn.const 1)).mem_FP
  exact (fresh.and fits).ite_mem_FP
    (mem_FP_pair pairFst_mem_FP (mem_FP_pair tick nxt)) id_mem_FP

variable {x : ℕ → Word} {f : Word → Word}

private theorem advance_state
    (step : ∀ n, f (pair (List.replicate n true) (x n)) = x (n + 1)) (y : Word) (i : ℕ) :
    advance f (state x y i) =
      if y ≠ x i ∧ (x (i + 1)).length ≤ y.length then state x y (i + 1)
      else state x y i := by
  simp only [advance, state, pairFst_pair, pairSnd_pair, List.length_replicate, step]

private def run (x : ℕ → Word) (f : Word → Word) (y : Word) (t : ℕ) : Word :=
  (advance f)^[t] (state x y 0)

/-- Only the initial word may exceed the query length. The index never
exceeds the number of elapsed rounds, including rounds spent frozen. -/
private theorem run_spec
    (step : ∀ n, f (pair (List.replicate n true) (x n)) = x (n + 1)) (y : Word) (t : ℕ) :
    ∃ i ≤ t, (x i).length ≤ (x 0).length + y.length ∧ run x f y t = state x y i := by
  induction t with
  | zero => exact ⟨0, le_rfl, by omega, rfl⟩
  | succ t ih =>
    obtain ⟨i, hi, hw, hr⟩ := ih
    have hs : run x f y (t + 1) = advance f (run x f y t) := by
      unfold run
      rw [Function.iterate_succ_apply']
    rw [hs, hr, advance_state step]
    by_cases h : y ≠ x i ∧ (x (i + 1)).length ≤ y.length
    · rw [ite_eq_left h]
      exact ⟨i + 1, Nat.succ_le_succ hi, h.2.trans (Nat.le_add_left _ _), rfl⟩
    · rw [ite_eq_right h]
      exact ⟨i, by omega, hw, rfl⟩

private theorem run_fp (hf : f ∈ FP)
    (step : ∀ n, f (pair (List.replicate n true) (x n)) = x (n + 1)) (B : ℕ) :
    (fun y => run x f y (B * y.length + B)) ∈ FP := by
  let clock := fun y : Word => List.replicate (B * y.length + B) true
  have hc : clock ∈ FP :=
    (((UnaryFn.const B).mul (UnaryFn.length id_mem_FP)).add (UnaryFn.const B)).mem_FP
  have init : (fun y => state x y 0) ∈ FP :=
    mem_FP_pair id_mem_FP (constFn_mem_FP (pair [] (x 0)))
  have wide : (fun y => pair y (pair (clock y) (x 0 ++ y))) ∈ FP :=
    mem_FP_pair id_mem_FP (mem_FP_pair hc (Cobham.appendFn_mem_FP (constFn_mem_FP (x 0)) id_mem_FP))
  have loop := iterate_mem_FP (advance_fp hf) init hc wide (fun y t ht => by
    change (run x f y t).length ≤ (pair y (pair (clock y) (x 0 ++ y))).length
    obtain ⟨i, hi, hw, hr⟩ := run_spec step y t
    rw [hr]
    simp only [state, clock, pair_length, List.length_replicate, List.length_append] at ht ⊢
    omega)
  refine mem_FP_of_eq loop fun y => ?_
  simp only [clock, List.length_replicate, run]

/-- Before the target index every required successor fits. An earlier
occurrence of the target is just as good, since it is absorbing. -/
private theorem reaches
    (step : ∀ n, f (pair (List.replicate n true) (x n)) = x (n + 1))
    (n : ℕ) (fits : ∀ j ≤ n, (x j).length ≤ (x n).length)
    (t i : ℕ) (hi : i ≤ n) (budget : n ≤ i + t) :
    x n = pairSnd (pairSnd ((advance f)^[t] (state x (x n) i))) := by
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, state, pairSnd_pair]
    exact congrArg x (by omega : n = i)
  | succ t ih =>
    by_cases hit : x n = x i
    · have stop : ¬ (x n ≠ x i ∧ (x (i + 1)).length ≤ (x n).length) := fun h => h.1 hit
      have fixed : advance f (state x (x n) i) = state x (x n) i := by
        rw [advance_state step, ite_eq_right stop]
      rw [Function.iterate_fixed fixed]
      simpa only [state, pairSnd_pair] using hit
    · have hne : n ≠ i := fun h => hit (congrArg x h)
      have hnext : i + 1 ≤ n := by omega
      rw [Function.iterate_succ_apply, advance_state step, ite_eq_left (And.intro hit (fits _ hnext))]
      exact ih (i + 1) hnext (by omega)

/-- Recognize only trajectory words, and recognize every word reached
within its linear time budget without a longer preceding word. -/
theorem monitor (x : ℕ → List Bool) (f : List Bool → List Bool) (hf : f ∈ FP)
    (step : ∀ n, f (pair (List.replicate n true) (x n)) = x (n + 1)) (B : ℕ) :
    ∃ L ∈ P, (∀ y ∈ L, ∃ n, y = x n) ∧ ∀ n, n ≤ B * (x n).length + B →
      (∀ j ≤ n, (x j).length ≤ (x n).length) → x n ∈ L := by
  let L : Language := {y | y = pairSnd (pairSnd (run x f y (B * y.length + B)))}
  have out := mem_FP_comp (mem_FP_comp (run_fp hf step B) pairSnd_mem_FP) pairSnd_mem_FP
  have hp : L ∈ P := FPPred.mem_P (equal_pred id_mem_FP out)
  refine ⟨L, hp, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, _, hr⟩ := run_spec step y (B * y.length + B)
    change y = pairSnd (pairSnd (run x f y (B * y.length + B))) at hy
    rw [hr, state, pairSnd_pair, pairSnd_pair] at hy
    exact ⟨i, hy⟩
  · intro n hn fits
    exact reaches step n fits (B * (x n).length + B) 0 (Nat.zero_le n) (by omega)

end
end ReplayTest
