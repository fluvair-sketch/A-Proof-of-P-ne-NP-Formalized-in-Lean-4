import CrossEndpoint

/-!
# Following a policy from a given prefix

The state is the original pair encoding. A successful verifier check freezes it;
otherwise we append the policy bit. Only forced choices below the initial query
matter for correctness.
-/

namespace Follow

open Complexity
open Complexity.SAT.ThreeSAT (Witness)
open scoped Classical

def Ext (q : LivePairs.Query) (w : List Bool) :=
  Witness q.1 w ∧ q.2 <+: w

def Controls (q : LivePairs.Query) (H : Language) :=
  ∀ p : List Bool, q.2 <+: p → ∀ b : Bool, LiveFork.Forced (q.1, p) b →
    (pair q.1 p ∈ H ↔ b = true)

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

private noncomputable def search (H : Language) (z : List Bool) : List Bool :=
  pairSnd ((advance H)^[(pairFst z).length + 1] z)

private theorem search_mem_FP {H : Language} (hp : H ∈ P) : search H ∈ FP := by
  have ruler := ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)).mem_FP
  have loop := iterate_mem_FP_of_step_le (advance_mem_FP hp) id_mem_FP ruler 1
    (fun z n _ => by
      rw [Function.iterate_succ_apply']
      exact advance_length H _)
  refine mem_FP_of_eq (mem_FP_comp loop pairSnd_mem_FP) fun z => ?_
  change pairSnd ((advance H)^[(List.replicate ((pairFst z).length + 1) true).length] z) =
    pairSnd ((advance H)^[(pairFst z).length + 1] z)
  rw [List.length_replicate]

/-- If the chosen child were dead, the other bit would be forced. The
algorithm itself does not test whether either child is dead. -/
private theorem selected {q : LivePairs.Query} {H : Language} (hc : Controls q H)
    {p : List Bool} (he : q.2 <+: p) (live : LivePairs.yes (q.1, p))
    (hw : ¬ Witness q.1 p) :
    LivePairs.yes (LiveFork.child (q.1, p) (decide (pair q.1 p ∈ H))) := by
  let b := decide (pair q.1 p ∈ H)
  change LivePairs.yes (LiveFork.child (q.1, p) b)
  by_contra miss
  have forced := Branches.missing live hw miss
  have conflict : b = true ↔ (!b) = true :=
    (decide_eq_true_iff (p := pair q.1 p ∈ H)).trans (hc p he _ forced)
  cases b <;> simp at conflict

private theorem finish {q : LivePairs.Query} {H : Language} (hc : Controls q H)
    (p : List Bool) (n : Nat) (he : q.2 <+: p) (live : LivePairs.yes (q.1, p))
    (budget : q.1.length + 1 ≤ p.length + n) :
    Ext q (pairSnd ((advance H)^[n] (pair q.1 p))) := by
  induction n generalizing p with
  | zero =>
      rw [Function.iterate_zero_apply, pairSnd_pair]
      refine ⟨?_, he⟩
      change PNP.PrefixLanguage.Live q.1 p at live
      obtain ⟨w, hw, t, rfl⟩ := live
      have bound := SAT.ThreeSAT.witness_length_le q.1 (p ++ t) hw
      rw [List.length_append] at bound
      have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [ht] using hw
  | succ n ih =>
      by_cases hw : Witness q.1 p
      · have h := (mem_pairLang_pair Witness q.1 p).mpr hw
        have fixed : advance H (pair q.1 p) = pair q.1 p := by rw [advance, ite_eq_left h]
        rw [Function.iterate_fixed fixed, pairSnd_pair]
        exact ⟨hw, he⟩
      · let b := decide (pair q.1 p ∈ H)
        have h := mt (mem_pairLang_pair Witness q.1 p).mp hw
        have move : advance H (pair q.1 p) = pair q.1 (p ++ [b]) := by
          rw [advance, ite_eq_right h]
          exact List.append_assoc (delimit q.1) p [b]
        rw [Function.iterate_succ_apply, move]
        refine ih (p ++ [b]) (he.trans (List.prefix_append p [b])) (selected hc he live hw) ?_
        rw [List.length_append]
        change q.1.length + 1 ≤ p.length + 1 + n
        omega

/-- One polynomial-time function works for every live query whose extensions
are controlled by the policy. Short witnesses are returned unchanged. -/
theorem run (H : Language) (hp : H ∈ P) :
    ∃ f ∈ FP, ∀ q : LivePairs.Query, LivePairs.yes q → Controls q H →
      Ext q (f (FixedTests.packed q)) := by
  refine ⟨search H, search_mem_FP hp, ?_⟩
  intro q live hc
  rw [FixedTests.packed, search, pairFst_pair]
  exact finish hc q.2 (q.1.length + 1) List.prefix_rfl live (by omega)

private theorem equal_pred {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred fun z => a z = b z := by
  have hlen : ∀ z, (Cobham.eqFlag (a z) (b z)).length ≤ 1 := by
    intro z
    rcases Cobham.eqFlag_flag (a z) (b z) with h | h <;> simp [h]
  exact (FPPred.of_bounded_key (eqFlagFn_mem_FP ha hb) hlen (fun s => s = [true])).of_iff
    fun z => Cobham.eqFlag_eq_true_iff (a z) (b z)

/-- Re-encode the query to reject malformed inputs before accepting the
candidate as a witness extending the decoded prefix. -/
theorem success {f} (hf : f ∈ FP) :
    {z : List Bool | ∃ q, z = FixedTests.packed q ∧ Ext q (f z)} ∈ P := by
  have code := equal_pred id_mem_FP (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP)
  have check := verifier.comp (mem_FP_pair pairFst_mem_FP hf)
  have pref : FPPred fun z => pairSnd z <+: f z :=
    (equal_pred pairSnd_mem_FP (take_mem_FP hf (UnaryFn.length pairSnd_mem_FP))).of_iff
      fun _ => List.prefix_iff_eq_take.symm
  apply FPPred.mem_P
  refine (code.and (check.and pref)).of_iff ?_
  intro z
  change (z = pair (pairFst z) (pairSnd z) ∧
      pair (pairFst z) (f z) ∈ pairLang Witness ∧ pairSnd z <+: f z) ↔
    ∃ q, z = FixedTests.packed q ∧ Ext q (f z)
  rw [mem_pairLang_pair]
  constructor
  · rintro ⟨hz, hw, he⟩
    exact ⟨(pairFst z, pairSnd z), hz, hw, he⟩
  · rintro ⟨q, rfl, hw, he⟩
    rw [FixedTests.packed, pairFst_pair, pairSnd_pair]
    exact ⟨rfl, hw, he⟩

end Follow
