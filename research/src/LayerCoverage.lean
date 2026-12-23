import BoardEnd
import CoLevel

/-! A fixed-level square covers every failure of one ordinary program.
Consequently just ONE yes instance suffices for hardness. That yes
instance can depend on k, and is fixed before any input arrives.
The reduction need not preserve the original root on solved queries. -/
namespace BarrierRoundTrip.Coverage
open Complexity LivePairs FixedTests CheckedMenu
open scoped Classical
noncomputable section
abbrev Y := PNP.PrefixLanguage.language
abbrev L := Board.language

theorem packed_yes (q : Query) : packed q ∈ Y ↔ yes q :=
  mem_pairLang_pair _ _ _

theorem prefix_hard : NPHard Y := by
  apply SAT.ThreeSAT.NPHard_language.of_reduction
  refine ⟨fun x => pair x [],mem_FP_pair id_mem_FP (constFn_mem_FP []),fun x => ?_⟩
  dsimp only
  rw [SAT.ThreeSAT.mem_language_iff_witness]
  rw [show pair x [] = packed (x,[]) by rfl,packed_yes]
  exact ⟨fun ⟨w,h⟩ => ⟨w,h,List.nil_prefix⟩,fun ⟨w,h,_⟩ => ⟨w,h⟩⟩

theorem inside (k : ℕ) : L k ⊆ Y := by
  rintro z ⟨canon,A,sq⟩
  obtain ⟨⟨_,_,pre⟩,sole⟩ := sq.1 none
  obtain ⟨w,h,t⟩ := (sole none).mpr rfl
  have ok : yes (Board.root z) := ⟨w,h,(pre none).1.trans t⟩
  exact canon ▸ (packed_yes _).mpr ok

theorem checked_inside (f : Program) : domain f ⊆ Y := by
  rintro z ⟨q,rfl,h⟩
  exact (packed_yes _).mpr (sound f _ h)

def covers (k : ℕ) (f : Program) := Y = domain f ∪ L k

theorem covered (k : ℕ) : ∃ f : Program, covers k f := by
  obtain ⟨f,build⟩ := SecondExchange.finite_square (m:=7) (by decide) k
  refine ⟨f, Set.Subset.antisymm ?_ (Set.union_subset (checked_inside f) (inside k))⟩
  rintro z ⟨x,p,rfl,h⟩
  by_cases got : good f (x,p)
  · exact Or.inl ((agrees f _).mpr got)
  · exact Or.inr ((Board.packed_iff k (x,p)).mpr (build _ h got))

/-- Send inputs in the easy, certified subset to one fixed positive
word, and leave all other words (including malformed words) unchanged. -/
theorem reduction {D T : Language} (easy : D ∈ P) (cover : Y = D ∪ T)
    (someYes : T.Nonempty) : Y ≤ₚ T := by
  obtain ⟨y,pos⟩ := someYes
  have gate : FPPred (fun x => x ∈ D) := exists_decisionFn_of_mem_P easy
  refine ⟨fun x => if x ∈ D then y else x,
    gate.ite_mem_FP (constFn_mem_FP _) id_mem_FP,fun x => ?_⟩
  dsimp only
  rw [cover,Set.mem_union]
  by_cases solved : x ∈ D
  · rw [ite_eq_left solved]; exact ⟨fun _ => pos,fun _ => Or.inl solved⟩
  · rw [ite_eq_right solved,or_iff_right solved]

theorem hard_of_hit {k : ℕ} (hit : (L k).Nonempty) : NPHard (L k) := by
  obtain ⟨f,h⟩ := covered k
  exact prefix_hard.of_reduction (reduction (poly f) h hit)

theorem hard_nonempty {T : Language} (h : NPHard T) : T.Nonempty := by
  have full : (Set.univ : Language) ∈ P := FPPred.mem_P (FPPred.const True)
  obtain ⟨f,_,ok⟩ := h _ (P_subset_NP full)
  exact ⟨_,(ok []).mp (Set.mem_univ _)⟩

theorem hard_iff (k : ℕ) : NPHard (L k) ↔ (L k).Nonempty :=
  ⟨hard_nonempty,hard_of_hit⟩

theorem decision_iff (k : ℕ) : L k ∈ P ↔ P = NP := by
  refine ⟨fun dec => ?_,fun eq => Board.decidable_after_return eq k⟩
  by_cases hit : (L k).Nonempty
  · exact (hard_of_hit hit).P_eq_NP_of_mem_P dec
  · exact Board.missing_level (Set.not_nonempty_iff_eq_empty.mp hit)

theorem conp_iff (k : ℕ) : L k ∈ coNP ↔ NP = coNP := by
  constructor
  · intro mem
    by_cases hit : (L k).Nonempty
    · have sub : NP ⊆ coNP := by
        intro T ht
        obtain ⟨f,hf,eq⟩ := hard_of_hit hit T ht
        rw [show T = f ⁻¹' L k from Set.ext eq]
        exact mem_complClass.mpr (mem_NP_preimage hf (mem_complClass.mp mem))
      refine Set.Subset.antisymm sub ?_
      intro T ht
      have z := mem_complClass.mp (sub (mem_complClass.mp ht))
      rwa [compl_compl] at z
    · exact NP_eq_coNP_of_P_eq_NP
        (Board.missing_level (Set.not_nonempty_iff_eq_empty.mp hit))
  · intro eq
    have h := Board.in_sigma_two k
    rw [CoLevel.sigma_two_iff.mpr eq,eq] at h
    exact h

theorem all_hard_iff : (∀ k, NPHard (L k)) ↔ P ≠ NP := by
  simp_rw [hard_iff]
  exact Board.survival
end
end BarrierRoundTrip.Coverage

#print axioms BarrierRoundTrip.Coverage.covered
#print axioms BarrierRoundTrip.Coverage.hard_iff
#print axioms BarrierRoundTrip.Coverage.decision_iff
#print axioms BarrierRoundTrip.Coverage.conp_iff
#print axioms BarrierRoundTrip.Coverage.all_hard_iff
