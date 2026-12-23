import Protected

/-! # Avoiding any finite set of formulas at an exceptional point

For a fixed formula only finitely many prefixes can be live. A test of the
first component transfers this restriction to the positive representative,
even if the original query is negative and its prefix is arbitrarily long.
-/

namespace FreshFormula
open LivePairs OnePoint PNP

private theorem bounded_words (N : ℕ) :
    ∃ s : Finset (List Bool), ∀ w : List Bool, w.length ≤ N → w ∈ s := by
  induction N with
  | zero =>
    refine ⟨{[]}, ?_⟩
    intro w hw
    cases w with
    | nil => exact Finset.mem_singleton_self _
    | cons b w => simp at hw
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨insert [] (s.image (List.cons false) ∪ s.image (List.cons true)), ?_⟩
    intro w hw
    cases w with
    | nil => exact Finset.mem_insert_self _ _
    | cons b w =>
      have hw' := hs w (by simpa using hw)
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_union]
      cases b
      · exact Or.inl (Finset.mem_image.mpr ⟨w, hw', rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨w, hw', rfl⟩)

open Complexity in
private theorem reads_formula (x : List Bool) :
    ∃ k, ∀ a q : Query, view k a = view k q → (a.1 = x ↔ q.1 = x) := by
  have test : {u : List Bool | pairFst u = x} ∈ P := by
    have flag : (fun u => Cobham.eqFlag (pairFst u) x) ∈ FP :=
      eqFlagFn_mem_FP pairFst_mem_FP (constFn_mem_FP x)
    have bound : ∀ u, (Cobham.eqFlag (pairFst u) x).length ≤ 1 := by
      intro u
      rcases Cobham.eqFlag_flag (pairFst u) x with e | e <;> simp [e]
    apply FPPred.mem_P
    exact (FPPred.of_bounded_key flag bound (fun s => s = [true])).of_iff
      fun u => Cobham.eqFlag_eq_true_iff (pairFst u) x
  obtain ⟨k, cap⟩ := ClockBridge.captured_of_mem_P_of_sweep ClockBridge.markedSweep test
  refine ⟨k, ?_⟩
  intro a q same
  simpa only [decide_eq_decide, Set.mem_ofPred_eq, pairFst_pair] using
    cap.constant_on_types (u := pair a.1 a.2) (v := pair q.1 q.2) same

/-- A single coordinate excludes every query on `x`, not just its live prefixes. -/
theorem exclude_formula {z : Point} (h : Exceptional z) (x : List Bool) :
    ∃ m, ∀ q : Query, profile q m = z m → q.1 ≠ x := by
  obtain ⟨k, read⟩ := reads_formula x
  obtain ⟨s, cover⟩ := bounded_words (x.length + 1)
  obtain ⟨l, isolate⟩ := FiniteSplit.isolate_finset (s.image (fun p => (x, p)))
  let m := max k l
  refine ⟨m, ?_⟩
  intro q eq qx
  obtain ⟨a, ha, va⟩ := realize h.1 m
  obtain ⟨b, hb, vb⟩ := realize h.2 m
  have aq := (entry_eq m a q).mp ((va m le_rfl).trans eq.symm)
  have ax := (read a q (lower (le_max_left k l) aq)).mpr qx
  have mem : a ∈ s.image (fun p => (x, p)) := by
    obtain ⟨w, hw, hp⟩ := ha
    have len := hp.length_le.trans (Complexity.SAT.ThreeSAT.witness_length_le a.1 w hw)
    rw [ax] at len
    exact Finset.mem_image.mpr ⟨a.2, cover a.2 len, Prod.ext ax.symm rfl⟩
  have ba := (entry_eq m b a).mp ((vb m le_rfl).trans (va m le_rfl).symm)
  have same : b = a := isolate a mem b (lower (le_max_right k l) ba)
  subst b
  exact hb ha

/-- Either answer occurs through level `k` outside any prescribed finite
set of formulas. The forbidden set is independent of the prefix. -/
theorem avoid {z : Point} (h : Exceptional z) (k : ℕ) (S : Finset (List Bool)) (b : Bool) :
    ∃ q : Query, q.1 ∉ S ∧ (yes q ↔ b = true) ∧ ∀ j ≤ k, profile q j = z j := by
  choose level exclude_at using exclude_formula h
  have hz : z ∈ side {q : Query | yes q ↔ b = true} := by
    cases b
    · simpa [OnePoint.neg] using h.2
    · simpa [OnePoint.pos] using h.1
  obtain ⟨q, hq, eq⟩ := realize hz (max k (S.sup level))
  refine ⟨q, ?_, hq, fun j hj => eq j (hj.trans (le_max_left _ _))⟩
  intro mem
  have le := (Finset.le_sup (f := level) mem).trans (le_max_right k (S.sup level))
  exact exclude_at q.1 q (eq _ le) rfl

/-- The formula length itself can be forced above any bound on either side. -/
theorem escape {z : Point} (h : Exceptional z) (k N : ℕ) (b : Bool) :
    ∃ q : Query, N < q.1.length ∧ (yes q ↔ b = true) ∧ ∀ j ≤ k, profile q j = z j := by
  obtain ⟨s, cover⟩ := bounded_words N
  obtain ⟨q, fresh, ans, eq⟩ := avoid h k s b
  exact ⟨q, lt_of_not_ge (fun le => fresh (cover q.1 le)), ans, eq⟩

end FreshFormula
