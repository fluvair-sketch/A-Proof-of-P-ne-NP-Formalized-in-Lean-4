import ClockZero

/-! Exactly what may be put in the P part of the first two ticks?
Every sound P slice of 3-SAT, and only those slices, can be removed
with this switch while preserving the entire projected language.
If even ONE satisfiable input is left, the residual disagreement at
the same two ticks is again NP-complete. -/
namespace BarrierRoundTrip.Boundary
open Complexity
open Shores (SAT3)
open Stars (W)
open scoped Classical
noncomputable section

def cutBy (D : Language) (x : W) := toggle x (x ∉ D)
def safe (D : Language) := ∀ x, preserves x (cutBy D x)
def unresolved (D : Language) : Language := {x | ¬atZero x (cutBy D x)}
def soundSlice (D : Language) := D ∈ P ∧ safe D

theorem safe_iff (D : Language) : safe D ↔ D ⊆ SAT3 := by
  constructor
  · intro h x chosen
    exact Classical.byContradiction fun no => (same_inputs x _).mp (h x) no chosen
  · intro sub x
    exact (same_inputs x _).mpr fun no h => no (sub h)

theorem remainder {D : Language} (h : safe D) : unresolved D=SAT3 \ D := by
  ext x
  have e : atZero x (cutBy D x) ↔ (x ∉ D ↔ x ∉ SAT3) :=
    (and_iff_right (h x)).symm.trans (one_switch x (x ∉ D))
  change ¬atZero x (cutBy D x) ↔ x ∈ SAT3 ∧ x ∉ D
  rw [e]
  have sub : x ∈ D → x ∈ SAT3 := fun j => (safe_iff D).mp h j
  by_cases sat : x ∈ SAT3
  · simp [sat]
  · simp [sat,mt sub sat]

theorem predicate {D : Language} (h : D ∈ P) :
    FPPred (fun z => cutBy D (pairFst z) (pairSnd z)) := by
  have test : FPPred (fun x => x ∈ D) := exists_decisionFn_of_mem_P h
  have zero := Board.eq_fp pairSnd_mem_FP
    (mem_FP_comp pairFst_mem_FP (Shores.repeated_fp false))
  exact (Thread.candidate_fp pairFst_mem_FP pairSnd_mem_FP).and
    (zero.not.or (test.comp pairFst_mem_FP).not)

def replaceOn (D : Language) (v x : W) := if x ∈ D then v else x
theorem replace_fast {D : Language} (h : D ∈ P) (v : W) : replaceOn D v ∈ FP := by
  have test : FPPred (fun x => x ∈ D) := exists_decisionFn_of_mem_P h
  exact test.ite_mem_FP (constFn_mem_FP v) id_mem_FP

theorem upper {D : Language} (h : soundSlice D) : unresolved D ∈ NP := by
  let no := SAT.ThreeSAT.fallbackEncoding
  have miss : no ∉ SAT3 := SAT.ThreeSAT.fallbackEncoding_not_mem_language
  have e : unresolved D = replaceOn D no ⁻¹' SAT3 := by
    rw [remainder h.2]
    ext x
    by_cases chosen : x ∈ D <;> simp [replaceOn,chosen,miss]
  rw [e]
  exact mem_NP_preimage (replace_fast h.1 _) SAT.ThreeSAT.language_mem_NP

/-- An ordinary many-one reduction. The one survivor is a constant in
the reduction for fixed D. There is no algorithm here for producing a
survivor uniformly from an arbitrary description of D. -/
theorem reduction {D : Language} (h : soundSlice D) {v : W} (remains : v ∈ unresolved D)
    (x : W) : x ∈ SAT3 ↔ replaceOn D v x ∈ unresolved D := by
  by_cases chosen : x ∈ D
  · rw [replaceOn,ite_eq_left chosen]
    exact iff_of_true ((safe_iff D).mp h.2 chosen) remains
  · rw [replaceOn,ite_eq_right chosen,remainder h.2,Set.mem_sdiff]
    exact (and_iff_left chosen).symm

theorem still_complete {D : Language} (h : soundSlice D) {v : W}
    (remains : v ∈ unresolved D) : NPComplete (unresolved D) := by
  refine ⟨upper h,SAT.ThreeSAT.NPHard_language.of_reduction
    ⟨replaceOn D v,replace_fast h.1 _,reduction h remains⟩⟩

theorem dichotomy {D : Language} (h : soundSlice D) :
    (unresolved D=∅ ↔ D=SAT3) ∧
    (unresolved D=∅ ∨ NPComplete (unresolved D)) ∧
    (unresolved D ∈ P ↔ P=NP) := by
  have e : unresolved D=∅ ↔ D=SAT3 := by
    rw [remainder h.2,Set.sdiff_eq_empty]
    exact ⟨fun sub => Set.Subset.antisymm ((safe_iff D).mp h.2) sub,fun eq => eq.ge⟩
  have two : unresolved D=∅ ∨ NPComplete (unresolved D) := by
    rcases (unresolved D).eq_empty_or_nonempty with z|⟨v,p⟩
    · exact Or.inl z
    · exact Or.inr (still_complete h p)
  refine ⟨e,two,?_⟩
  constructor
  · intro p
    rcases two with z|full
    · apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
      change SAT3 ∈ P
      rw [← e.mp z]
      exact h.1
    · exact full.2.P_eq_NP_of_mem_P p
  · intro eq;exact eq.symm ▸ upper h

/-- A completely concrete P-slice, available without any collapse
assumption. Both the removed word and an untouched positive word are
explicit. -/
def singleton (v : W) : Language := {v}
theorem single_safe {v : W} (yes : v ∈ SAT3) : soundSlice (singleton v) := by
  refine ⟨?_,(safe_iff _).mpr (Set.singleton_subset_iff.mpr yes)⟩
  exact FPPred.mem_P (Board.eq_fp id_mem_FP (constFn_mem_FP v))

theorem one_survivor {v w : W} (yes : v ∈ SAT3) (yes' : w ∈ SAT3) (ne : w≠v) :
    let D := singleton v
    soundSlice D ∧ v ∉ unresolved D ∧ w ∈ unresolved D ∧ NPComplete (unresolved D) := by
  have e := single_safe yes
  have rest : w ∈ unresolved (singleton v) := by rw [remainder e.2];exact ⟨yes',ne⟩
  exact ⟨e,by rw [remainder e.2];exact fun h => h.2 rfl,rest,still_complete e rest⟩

end
end BarrierRoundTrip.Boundary
#print axioms BarrierRoundTrip.Boundary.safe_iff
#print axioms BarrierRoundTrip.Boundary.remainder
#print axioms BarrierRoundTrip.Boundary.predicate
#print axioms BarrierRoundTrip.Boundary.still_complete
#print axioms BarrierRoundTrip.Boundary.dichotomy
#print axioms BarrierRoundTrip.Boundary.one_survivor
