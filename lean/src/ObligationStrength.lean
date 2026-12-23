import ActualGap
import Complexitylib.SAT.ThreeSAT.Completeness

/-!
Compare the open proposition with the original complexity classes.
Only the admission-free side of the project is imported. The transfer below
also works at individual finite levels, with no separation hypothesis.
-/
namespace ObligationStrength
open Complexity PNP LivePairs FixedTests CheckedMenu
open PNP.ArithmeticTransfer (SourceTransfer)
open scoped Classical

theorem root_yes (x : Word) : yes (x, []) ↔ x ∈ SAT.ThreeSAT.language := by
  rw [SAT.ThreeSAT.mem_language_iff_witness]
  constructor
  · rintro ⟨w, hw, _⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, hw, w, rfl⟩

/-- An FP reduction on all binary words, including malformed encodings. -/
theorem to_prefix : SAT.ThreeSAT.language ≤ₚ PrefixLanguage.language := by
  refine ⟨fun x => pair x [], mem_FP_pair id_mem_FP (constFn_mem_FP []), ?_⟩
  intro x
  exact (root_yes x).symm.trans (mem_pairLang_pair PrefixLanguage.Live x []).symm

theorem prefix_complete : NPComplete PrefixLanguage.language :=
  SAT.ThreeSAT.NPComplete_language.transfer PrefixLanguage.mem_NP to_prefix

/-- This identifies the difficulty of R1. Neither side is asserted. -/
theorem r1_iff_separation : SourceTransfer ↔ Complexity.P ≠ Complexity.NP :=
  LiveFork.r1_language.trans (not_congr prefix_complete.mem_P_iff_P_eq_NP)

/-- A positive and a negative exact 3CNF. Both queries have empty prefixes.
The negative encoding must actually pass the syntax test. -/
def RootPair (k : ℕ) (x y : Word) : Prop :=
  x ∈ SAT.ThreeSAT.language ∧ y ∈ SAT.ThreeSAT.Syntax.language ∧
  y ∉ SAT.ThreeSAT.language ∧ view k (x, []) = view k (y, [])

/-- One reduction works for all levels. Pull back the target inventory and
the syntax test before choosing the two input queries. The resulting input
level may be larger than k. No assumption of a collision at that level. -/
theorem transfer_to_roots :
    ∃ g ∈ FP, ∀ k : ℕ, ∃ m ≥ k, ∀ p : LivePairs.Pair, opp p → same m p →
      RootPair k (g (packed p.1)) (g (packed p.2)) := by
  obtain ⟨g, hg, red⟩ :=
    SAT.ThreeSAT.NPHard_language PrefixLanguage.language PrefixLanguage.mem_NP
  have truth (a : Query) : yes a ↔ g (packed a) ∈ SAT.ThreeSAT.language :=
    (mem_pairLang_pair PrefixLanguage.Live a.1 a.2).symm.trans (red (packed a))
  obtain ⟨t, syntaxTest⟩ := (FixedTests.test_iff _).mp
    (mem_P_preimage hg SAT.ThreeSAT.Syntax.language_mem_P)
  refine ⟨g, hg, fun k => ?_⟩
  obtain ⟨l, drop⟩ := FixedTests.modulus (mem_FP_pair hg (constFn_mem_FP [])) k
  refine ⟨max k (max t l), le_max_left _ _, fun p signs eq => ?_⟩
  have e : view (max t l) p.1 = view (max t l) p.2 := lower (le_max_right _ _) eq
  have pos := (truth p.1).mp signs.1
  have valid : g (packed p.1) ∈ SAT.ThreeSAT.Syntax.language :=
    (show g (packed p.1) ∈ SAT.CNFSAT.language ∩ SAT.ThreeSAT.Syntax.language from
      SAT.ThreeSAT.language_eq_cnfsat_inter_syntax ▸ pos).2
  have agrees := syntaxTest.constant_on_types (u := packed p.1) (v := packed p.2)
    (lower (le_max_left t l) e)
  exact ⟨pos, (decide_eq_decide.mp agrees).mp valid, mt (truth p.2).mpr signs.2,
    drop _ _ (lower (le_max_right t l) e)⟩

theorem roots_iff : SourceTransfer ↔ ∀ k, ∃ x y, RootPair k x y := by
  rw [LivePairs.levels]
  constructor
  · intro all k
    obtain ⟨g, _, step⟩ := transfer_to_roots
    obtain ⟨m, _, liftPair⟩ := step k
    obtain ⟨p, hp, eq⟩ := all m
    exact ⟨_, _, liftPair p hp eq⟩
  · intro all k
    obtain ⟨x, y, hx, _, hy, eq⟩ := all k
    exact ⟨((x, []), (y, [])), ⟨(root_yes x).mpr hx, mt (root_yes y).mp hy⟩, eq⟩

/-- The abstract score law alone is satisfiable just by restating verification.
This definition does not implement the proposed circuit or integer compiler. -/
noncomputable def verifierScale : ActualGap.Scale where
  cost q w := if Follow.Ext q w then 0 else 1
  low _ := 0
  step _ := 1
  pos _ := by decide
  law _ _ := rfl

/-- Pick the level after the finite program menu. A root collision there
suffices to force a positive signed gap for every program on the same input. -/
theorem menu_level (S : Finset Program) :
    ∃ l, ∀ k ≥ l, ∀ x y, RootPair k x y →
      ∃ w, Follow.Ext (x, []) w ∧ ∀ f ∈ S, ∀ c : ActualGap.Scale,
        ActualGap.gap c f (x, []) w = c.step (x, []) := by
  obtain ⟨l, cutoff⟩ := ObservationAxis.receipt S
  refine ⟨l, fun k ge x y h => ?_⟩
  have live := (root_yes x).mpr h.1
  have dead := mt (root_yes y).mp h.2.2.1
  have missed := cutoff k ge ((x, []), (y, [])) ⟨live, dead⟩ h.2.2.2
  obtain ⟨w, hw⟩ := live
  exact ⟨w, hw, fun f hf c => (ActualGap.plus c f _ _).mpr ⟨hw, missed f hf⟩⟩

end ObligationStrength

#print axioms ObligationStrength.prefix_complete
#print axioms ObligationStrength.r1_iff_separation
#print axioms ObligationStrength.transfer_to_roots
#print axioms ObligationStrength.roots_iff
#print axioms ObligationStrength.verifierScale
#print axioms ObligationStrength.menu_level
