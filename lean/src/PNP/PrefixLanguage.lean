import Complexitylib.Classes.P.Bridge
import Complexitylib.Classes.P.Pairing
import Complexitylib.Classes.P.StringAccess
import Complexitylib.Classes.P.Verdict
import Complexitylib.SAT.ThreeSAT.Headline

/-!
# Prefixes of 3SAT witnesses

A query encodes a formula and a proposed prefix. The certificate is the full
witness, so the verifier can reuse the existing 3SAT verifier unchanged.
-/

namespace PNP.PrefixLanguage

abbrev Word := List Bool

/-- Some 3SAT witness for `x` starts with `pref`. -/
def Live (x pref : Word) : Prop :=
  ∃ w : Word, Complexity.SAT.ThreeSAT.Witness x w ∧ pref <+: w

/-- The language of canonically paired live queries. -/
def language : Complexity.Language := Complexity.pairLang Live

open Complexity

private def Certifies (query w : Word) : Prop :=
  ∃ x pref, query = pair x pref ∧ SAT.ThreeSAT.Witness x w ∧ pref <+: w

private theorem mem_iff_certificate (query : Word) :
    query ∈ language ↔ ∃ w, Certifies query w := by
  constructor
  · rintro ⟨x, pref, hq, w, hw, hp⟩
    exact ⟨w, x, pref, hq, hw, hp⟩
  · rintro ⟨w, x, pref, hq, hw, hp⟩
    exact ⟨x, pref, hq, w, hw, hp⟩

private theorem certificate_length (query w : Word) (h : Certifies query w) :
    w.length ≤ query.length + 1 := by
  obtain ⟨x, pref, rfl, hw, _⟩ := h
  have hx := pairFst_length_le (pair x pref)
  rw [pairFst_pair] at hx
  exact (SAT.ThreeSAT.witness_length_le x w hw).trans (Nat.succ_le_succ hx)

/-- The string equality flag always has length one. -/
private theorem wordEq_pred {a b : Word → Word} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred fun z => a z = b z := by
  have hlen : ∀ z, (Cobham.eqFlag (a z) (b z)).length ≤ 1 := by
    intro z
    rcases Cobham.eqFlag_flag (a z) (b z) with h | h <;> simp [h]
  exact (FPPred.of_bounded_key (eqFlagFn_mem_FP ha hb) hlen (fun s => s = [true])).of_iff
    fun z => Cobham.eqFlag_eq_true_iff (a z) (b z)

private theorem prefix_pred {p w : Word → Word} (hp : p ∈ FP) (hw : w ∈ FP) :
    FPPred fun z => p z <+: w z :=
  (wordEq_pred hp (take_mem_FP hw (UnaryFn.length hp))).of_iff
    fun _ => List.prefix_iff_eq_take.symm

/-- Re-encoding both levels at once rejects malformed inputs, even though
`pairFst` and `pairSnd` are total functions. -/
private theorem verifier_iff (z : Word) :
    z ∈ pairLang Certifies ↔
      z = pair (pair (pairFst (pairFst z)) (pairSnd (pairFst z))) (pairSnd z) ∧
      pair (pairFst (pairFst z)) (pairSnd z) ∈ pairLang SAT.ThreeSAT.Witness ∧
      pairSnd (pairFst z) <+: pairSnd z := by
  rw [mem_pairLang_pair]
  constructor
  · rintro ⟨query, w, rfl, x, pref, rfl, hw, hp⟩
    simp only [pairFst_pair, pairSnd_pair]
    exact ⟨trivial, hw, hp⟩
  · rintro ⟨hz, hw, hp⟩
    exact ⟨_, pairSnd z, hz, pairFst (pairFst z), pairSnd (pairFst z), rfl, hw, hp⟩

private theorem verifier_mem_P : pairLang Certifies ∈ P := by
  have hx : (fun z => pairFst (pairFst z)) ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hp : (fun z => pairSnd (pairFst z)) ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hcode := wordEq_pred id_mem_FP (mem_FP_pair (mem_FP_pair hx hp) pairSnd_mem_FP)
  have hsat : FPPred fun z => z ∈ pairLang SAT.ThreeSAT.Witness :=
    exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P
  have hw := hsat.comp (mem_FP_pair hx pairSnd_mem_FP)
  apply FPPred.mem_P
  exact (hcode.and (hw.and (prefix_pred hp pairSnd_mem_FP))).of_iff
    fun z => (verifier_iff z).symm

/-- Witness-prefix extension for 3SAT is in NP. -/
theorem mem_NP : language ∈ Complexity.NP :=
  Complexity.NP.mem_NP_of_linear_witness certificate_length mem_iff_certificate verifier_mem_P

end PNP.PrefixLanguage
