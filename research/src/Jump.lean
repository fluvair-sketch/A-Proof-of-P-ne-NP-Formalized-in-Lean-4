import CrossEndpoint
import Complexitylib.Classes.P.Iterate

/-! # Coloring bounded, strictly growing prefix jumps

A step flips a bit exactly when it replaces the prefix. The guard depends
only on the query, so opposite initial bits stay opposite. Once the length
budget is exhausted, an extra round cannot change the answer.
-/

namespace Jump
open Complexity
open PNP.PrefixLanguage (Word)

noncomputable section

private def state (b : Bool) (x p : Word) : Word := pair [b] (pair x p)

private def bit (s : Word) : Bool := (pairFst s)[0]?.getD false

private def step (f : Word → Word) (s : Word) : Word :=
  let z := pairSnd s
  if (pairSnd z).length < (f z).length ∧ (f z).length ≤ (pairFst z).length + 1 then
    pair (if bit s = true then [false] else [true]) (pair (pairFst z) (f z))
  else s

private theorem step_fp {f : Word → Word} (hf : f ∈ FP) : step f ∈ FP := by
  have hx := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have hp := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have hq := mem_FP_comp pairSnd_mem_FP hf
  have active := (FPPred.lt (UnaryFn.length hp) (UnaryFn.length hq)).and
    (FPPred.le (UnaryFn.length hq) ((UnaryFn.length hx).add (UnaryFn.const 1)))
  have hb : FPPred fun s => bit s = true := FPPred.getBit pairFst_mem_FP (UnaryFn.const 0)
  have flip := hb.ite_mem_FP (constFn_mem_FP [false]) (constFn_mem_FP [true])
  exact active.ite_mem_FP (mem_FP_pair flip (mem_FP_pair hx hq)) id_mem_FP

private theorem step_state (f : Word → Word) (b : Bool) (x p : Word) :
    step f (state b x p) =
      if p.length < (f (pair x p)).length ∧ (f (pair x p)).length ≤ x.length + 1 then
        state (!b) x (f (pair x p))
      else state b x p := by
  cases b <;> simp [step, state, bit]

/-- The width must accommodate the initial prefix even if it is already too long. -/
private theorem width (f : Word → Word) (x p w : Word) (b : Bool) (n : ℕ)
    (hx : x.length + 1 ≤ w.length) (hp : p.length ≤ w.length) :
    ((step f)^[n] (state b x p)).length ≤ (state false x w).length := by
  induction n generalizing p b with
  | zero =>
    simp only [Function.iterate_zero_apply, state, pair_length, List.length_cons, List.length_nil]
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply, step_state]
    split
    next h => exact ih (p := f (pair x p)) (b := !b) (h.2.trans hx)
    next => exact ih (p := p) (b := b) hp

private def finish (f : Word → Word) (z : Word) : Word :=
  (step f)^[(pairFst z).length + 1] (state false (pairFst z) (pairSnd z))

private theorem finish_fp {f : Word → Word} (hf : f ∈ FP) : finish f ∈ FP := by
  have init := mem_FP_pair (constFn_mem_FP [false]) (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP)
  have clock := Cobham.appendFn_mem_FP pairFst_mem_FP (constFn_mem_FP [true])
  have wide := mem_FP_pair (constFn_mem_FP [false])
    (mem_FP_pair pairFst_mem_FP (Cobham.appendFn_mem_FP pairSnd_mem_FP clock))
  have loop := iterate_mem_FP (step_fp hf) init clock wide (fun z n _ => by
    apply width f (pairFst z) (pairSnd z) (pairSnd z ++ (pairFst z ++ [true])) false n
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp only [List.length_append]
      omega)
  refine mem_FP_of_eq loop fun z => ?_
  simp only [finish, state, List.length_append, List.length_cons, List.length_nil]

/-- Compare runs with opposite bits and one round of difference. When the
shorter run has enough time, the longer run's extra round is idle. -/
private theorem offset (f : Word → Word) (x p : Word) (b : Bool) (n : ℕ)
    (budget : x.length + 1 ≤ p.length + n) :
    bit ((step f)^[n] (state (!b) x p)) = true ↔
      ¬ bit ((step f)^[n + 1] (state b x p)) = true := by
  induction n generalizing p b with
  | zero =>
    have stop : ¬ (p.length < (f (pair x p)).length ∧
        (f (pair x p)).length ≤ x.length + 1) := by omega
    change bit (state (!b) x p) = true ↔ ¬ bit (step f (state b x p)) = true
    rw [step_state, ite_eq_right stop]
    cases b <;> simp [state, bit]
  | succ n ih =>
    by_cases h : p.length < (f (pair x p)).length ∧ (f (pair x p)).length ≤ x.length + 1
    · have move (c : Bool) : step f (state c x p) = state (!c) x (f (pair x p)) := by
        rw [step_state, ite_eq_left h]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, move, move]
      exact ih (p := f (pair x p)) (b := !b) (by omega)
    · have stop (c : Bool) : step f (state c x p) = state c x p := by
        rw [step_state, ite_eq_right h]
      rw [Function.iterate_fixed (stop (!b)), Function.iterate_fixed (stop b)]
      cases b <;> simp [state, bit]

/-- One polynomial-time language separates the ends of every allowed jump. -/
theorem color (f : List Bool → List Bool) (hf : f ∈ FP) :
    ∃ H ∈ P, ∀ (x p : List Bool), p.length < (f (pair x p)).length →
      (f (pair x p)).length ≤ x.length + 1 →
      (pair x p ∈ H ↔ pair x (f (pair x p)) ∉ H) := by
  let H : Language := {z | bit (finish f z) = true}
  have hH : H ∈ P := FPPred.mem_P
    (FPPred.getBit (mem_FP_comp (finish_fp hf) pairFst_mem_FP) (UnaryFn.const 0))
  refine ⟨H, hH, ?_⟩
  intro x p grow bound
  change bit (finish f (pair x p)) = true ↔ ¬ bit (finish f (pair x (f (pair x p)))) = true
  simp only [finish, pairFst_pair, pairSnd_pair]
  rw [Function.iterate_succ_apply, step_state, ite_eq_left ⟨grow, bound⟩]
  exact offset f x (f (pair x p)) false x.length (by omega)

end
end Jump
