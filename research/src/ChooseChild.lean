import Protected
import Complexitylib.Classes.P.Iterate

/-!
# Deciding witness-prefix extension by choosing a live child

The state is the query itself. Since `pair x p` ends in the unmodified `p`,
appending one bit updates the prefix without changing the formula. A state
which already passes the verifier is left alone, even for a short witness.
-/

namespace ChooseChild

open Complexity
open Complexity.SAT.ThreeSAT (Witness)
open PNP.PrefixLanguage (Live)
open scoped Classical

private theorem verifier : FPPred fun z => z ∈ pairLang Witness :=
  exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P

private noncomputable def advance (H : Language) (z : List Bool) : List Bool :=
  if z ∈ pairLang Witness then z else z ++ [decide (z ∈ H)]

private theorem advance_mem_FP {H : Language} (hp : H ∈ P) : advance H ∈ FP := by
  have h : FPPred fun z => z ∈ H := exists_decisionFn_of_mem_P hp
  exact verifier.ite_mem_FP id_mem_FP (Cobham.appendFn_mem_FP id_mem_FP h.flag_mem_FP)

private theorem advance_length (H : Language) (z : List Bool) :
    (advance H z).length ≤ z.length + 1 := by
  unfold advance
  split
  · exact Nat.le_succ _
  · simp

private noncomputable def endState (H : Language) (z : List Bool) : List Bool :=
  (advance H)^[(pairFst z).length + 1] z

private theorem endState_mem_FP {H : Language} (hp : H ∈ P) : endState H ∈ FP := by
  have ruler := ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)).mem_FP
  have loop := iterate_mem_FP_of_step_le (advance_mem_FP hp) id_mem_FP ruler 1
    (fun z n _ => by
      rw [Function.iterate_succ_apply']
      exact advance_length H _)
  refine mem_FP_of_eq loop fun z => ?_
  change (advance H)^[(List.replicate ((pairFst z).length + 1) true).length] z =
    (advance H)^[(pairFst z).length + 1] z
  rw [List.length_replicate]

/-- Either we have stopped, or the remaining rounds suffice to reach the
witness bound. This also covers overlong starting prefixes, which are dead. -/
private theorem iterate_iff (H : Language)
    (good : ∀ x p, Live x p → ¬ Witness x p → Live x (p ++ [decide (pair x p ∈ H)]))
    (x p : List Bool) (n : Nat) (budget : Witness x p ∨ x.length + 1 ≤ p.length + n) :
    (advance H)^[n] (pair x p) ∈ pairLang Witness ↔ Live x p := by
  induction n generalizing p with
  | zero =>
      rw [Function.iterate_zero_apply, mem_pairLang_pair]
      constructor
      · intro hw
        exact ⟨p, hw, List.prefix_rfl⟩
      · rintro ⟨w, hw, t, rfl⟩
        rcases budget with h | h
        · exact h
        have hlen := SAT.ThreeSAT.witness_length_le x (p ++ t) hw
        rw [List.length_append] at hlen
        have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
        simpa [ht] using hw
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      by_cases hw : Witness x p
      · have h := (mem_pairLang_pair Witness x p).mpr hw
        have fixed : advance H (pair x p) = pair x p := by rw [advance, ite_eq_left h]
        rw [fixed]
        exact ih p (Or.inl hw)
      · have h := mt (mem_pairLang_pair Witness x p).mp hw
        let b := decide (pair x p ∈ H)
        have hmove : advance H (pair x p) = pair x (p ++ [b]) := by
          rw [advance, ite_eq_right h]
          exact List.append_assoc (delimit x) p [b]
        have hnext : x.length + 1 ≤ (p ++ [b]).length + n := by
          have hlen := budget.resolve_left hw
          rw [List.length_append]
          change x.length + 1 ≤ p.length + 1 + n
          omega
        rw [hmove, ih (p ++ [b]) (Or.inr hnext)]
        constructor
        · rintro ⟨w, hw', t, ht⟩
          exact ⟨w, hw', [b] ++ t, (List.append_assoc p [b] t).symm.trans ht⟩
        · exact fun hl => good x p hl hw

/-- Check the original encoding: appending bits to a malformed query must
not turn it into a yes-instance. -/
private theorem canonical : FPPred fun z => z = pair (pairFst z) (pairSnd z) := by
  have code := mem_FP_pair pairFst_mem_FP pairSnd_mem_FP
  have hlen : ∀ z, (Cobham.eqFlag z (pair (pairFst z) (pairSnd z))).length ≤ 1 := by
    intro z
    rcases Cobham.eqFlag_flag z (pair (pairFst z) (pairSnd z)) with h | h <;> simp [h]
  exact (FPPred.of_bounded_key (eqFlagFn_mem_FP id_mem_FP code) hlen
    (fun s => s = [true])).of_iff fun z => Cobham.eqFlag_eq_true_iff z _

/-- A single polynomial-time choice rule, used only at live non-witnesses,
decides the native prefix language on all inputs. Membership in `H` means right. -/
theorem solves (H : Language) (hp : H ∈ P)
    (good : ∀ (x p : List Bool), Live x p → ¬ Witness x p →
      Live x (p ++ [decide (pair x p ∈ H)])) : PNP.PrefixLanguage.language ∈ P := by
  have packed : ∀ x p, endState H (pair x p) ∈ pairLang Witness ↔ Live x p := by
    intro x p
    rw [endState, pairFst_pair]
    exact iterate_iff H good x p (x.length + 1) (Or.inr (by omega))
  apply FPPred.mem_P
  refine (canonical.and (verifier.comp (endState_mem_FP hp))).of_iff ?_
  intro z
  constructor
  · rintro ⟨hz, h⟩
    rw [hz] at h
    exact ⟨pairFst z, pairSnd z, hz, (packed _ _).mp h⟩
  · rintro ⟨x, p, rfl, hl⟩
    exact ⟨by rw [pairFst_pair, pairSnd_pair], (packed x p).mpr hl⟩

/-- It suffices to predict the right child's truth when exactly one child
is live. There is no condition on ties, including two dead children. -/
theorem solves_of_unique (H : Language) (hp : H ∈ P)
    (unique : ∀ (x p : List Bool),
      ((Live x (p ++ [false]) ∧ ¬ Live x (p ++ [true])) ∨
       (¬ Live x (p ++ [false]) ∧ Live x (p ++ [true]))) →
      (pair x p ∈ H ↔ Live x (p ++ [true]))) : PNP.PrefixLanguage.language ∈ P := by
  refine solves H hp ?_
  intro x p hl hn
  have child : Live x (p ++ [false]) ∨ Live x (p ++ [true]) := by
    obtain ⟨w, hw, t, rfl⟩ := hl
    cases t with
    | nil => exact (hn (by simpa using hw)).elim
    | cons b t =>
        have hb : Live x (p ++ [b]) := ⟨_, hw, t, List.append_assoc p [b] t⟩
        cases b
        · exact Or.inl hb
        · exact Or.inr hb
  by_cases h : pair x p ∈ H
  · rw [decide_eq_true h]
    by_contra hr
    exact hr ((unique x p (Or.inl ⟨child.resolve_right hr, hr⟩)).mp h)
  · rw [decide_eq_false h]
    by_contra hf
    have hr := child.resolve_left hf
    exact h ((unique x p (Or.inr ⟨hf, hr⟩)).mpr hr)

/-- The empty-prefix preimage is precisely the original 3SAT language. -/
theorem threeSAT_of_prefix (h : PNP.PrefixLanguage.language ∈ P) :
    SAT.ThreeSAT.language ∈ P := by
  have heq : SAT.ThreeSAT.language = (fun x => pair x []) ⁻¹' PNP.PrefixLanguage.language := by
    ext x
    change x ∈ SAT.ThreeSAT.language ↔ pair x [] ∈ pairLang Live
    rw [SAT.ThreeSAT.mem_language_iff_witness, mem_pairLang_pair]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, hw, w, rfl⟩
    · rintro ⟨w, hw, _⟩
      exact ⟨w, hw⟩
  rw [heq]
  exact mem_P_preimage (mem_FP_pair id_mem_FP (constFn_mem_FP [])) h

end ChooseChild
