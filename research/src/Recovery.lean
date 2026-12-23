import CrossEndpoint
import Complexitylib.Classes.P.Iterate

/-!
# Bounded recovery by switching strategies

A round follows one strategy for a bounded number of steps, then optionally
appends a chosen bit. Taking zero steps allows an immediate correction.
-/

namespace Recovery

open Complexity
open scoped Classical

noncomputable section

abbrev Word := List Bool

def done : Language := pairLang SAT.ThreeSAT.Witness

def pulse (H : Language) (z : Word) : Word :=
  if z ∈ done then z else z ++ [decide (z ∈ H)]

/-- One round, with `T` as the success condition for the remaining rounds. -/
def Round (S : List Language) (T : Language) : Language :=
  {z | z ∈ done ∨ ∃ H ∈ S, ∃ i : ℕ, i ≤ (pairFst z).length + 1 ∧
    ((pulse H)^[i] z ∈ T ∨ ∃ b : Bool, (pulse H)^[i] z ++ [b] ∈ T)}

def Win (S : List Language) : ℕ → Language
  | 0 => done
  | n + 1 => Round S (Win S n)

@[simp] theorem win_zero (S : List Language) (z : Word) :
    z ∈ Win S 0 ↔ z ∈ done := Iff.rfl

@[simp] theorem win_succ (S : List Language) (n : ℕ) (z : Word) :
    z ∈ Win S (n + 1) ↔ z ∈ done ∨ ∃ H ∈ S, ∃ i : ℕ, i ≤ (pairFst z).length + 1 ∧
      ((pulse H)^[i] z ∈ Win S n ∨ ∃ b : Bool, (pulse H)^[i] z ++ [b] ∈ Win S n) := Iff.rfl

private theorem verifier : FPPred fun z => z ∈ done :=
  exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P

private theorem pulse_mem_FP {H : Language} (hh : H ∈ P) : pulse H ∈ FP := by
  have test : FPPred fun z => z ∈ H := exists_decisionFn_of_mem_P hh
  exact verifier.ite_mem_FP id_mem_FP (Cobham.appendFn_mem_FP id_mem_FP test.flag_mem_FP)

private theorem pulse_length (H : Language) (z : Word) :
    (pulse H z).length ≤ z.length + 1 := by
  unfold pulse
  split
  · exact Nat.le_succ _
  · simp

/-- Run the strategy on the first component for as many steps as there are
bits in the second. Counting successful indices includes the empty run. -/
private theorem bounded_run {H : Language} (hh : H ∈ P) {p : Word → Prop} (hp : FPPred p) :
    FPPred fun z => ∃ i : ℕ, i ≤ (pairFst z).length + 1 ∧ p ((pulse H)^[i] z) := by
  have loop := iterate_mem_FP_of_step_le (pulse_mem_FP hh) pairFst_mem_FP pairSnd_mem_FP 1
    (fun z n _ => by
      rw [Function.iterate_succ_apply']
      exact pulse_length H _)
  have bound := (UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 2)
  refine (FPPred.lt (UnaryFn.const 0) (bound.count (hp.comp loop))).of_iff fun z => ?_
  simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_range,
    pairFst_pair, pairSnd_pair, List.length_replicate]
  exact exists_congr fun _ => and_congr Nat.lt_succ_iff Iff.rfl

private theorem optional_bit {T : Language} (ht : T ∈ P) :
    FPPred fun z => z ∈ T ∨ ∃ b : Bool, z ++ [b] ∈ T := by
  have test : FPPred fun z => z ∈ T := exists_decisionFn_of_mem_P ht
  have child (b : Bool) : FPPred fun z => z ++ [b] ∈ T :=
    test.comp (Cobham.appendFn_mem_FP id_mem_FP (constFn_mem_FP [b]))
  refine test.or (((child false).or (child true)).of_iff fun z => ?_)
  constructor
  · exact fun h => h.elim (fun hf => ⟨false, hf⟩) (fun ht' => ⟨true, ht'⟩)
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb

/-- A fixed strategy list gives a finite disjunction of bounded searches. -/
theorem round_poly (S : List Language) (hp : ∀ H ∈ S, H ∈ P) (T : Language) (ht : T ∈ P) :
    Round S T ∈ P := by
  apply FPPred.mem_P
  unfold Round
  simp only [Set.mem_ofPred_eq]
  refine verifier.or ?_
  induction S with
  | nil => exact (FPPred.const False).of_iff fun _ => by simp
  | cons H S ih =>
    have head := bounded_run (hp H (by simp)) (optional_bit ht)
    have tail := ih fun K hK => hp K (List.mem_cons.mpr (Or.inr hK))
    exact (head.or tail).of_iff fun _ => by rw [List.exists_mem_cons_iff]

/-- Each fixed number of rounds preserves polynomial-time decidability. -/
theorem poly (S : List Language) (hp : ∀ H ∈ S, H ∈ P) (n : ℕ) : Win S n ∈ P := by
  induction n with
  | zero => exact SAT.ThreeSAT.pairLang_witness_mem_P
  | succ n ih => exact round_poly S hp (Win S n) ih

end

end Recovery
