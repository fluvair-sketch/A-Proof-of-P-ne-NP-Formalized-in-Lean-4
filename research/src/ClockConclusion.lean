import ClockMachine
import ClockRemainder

/-! The conclusion needs one fixed pair of languages and one fixed
P slice. No hypothesis asserting that all polynomial-time programs
have to use the wiring is made. -/
namespace BarrierRoundTrip.Boundary
open Complexity
open Shores (SAT3)
open Stars (W)
open scoped Classical
noncomputable section

/-- The verifier defaults unmentioned variables to false. -/
def allFalse : Language := {x | SAT.ThreeSAT.Witness x []}

theorem easy_slice : soundSlice allFalse := by
  have test : FPPred (fun t => t ∈ pairLang SAT.ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P
  refine ⟨FPPred.mem_P ?_,(safe_iff _).mpr fun _ h =>
    (SAT.ThreeSAT.mem_language_iff_witness _).mpr ⟨[],h⟩⟩
  exact (test.comp (mem_FP_pair id_mem_FP (constFn_mem_FP []))).of_iff
    fun z => mem_pairLang_pair SAT.ThreeSAT.Witness z []

def negative (j : ℕ) : SAT.CNF := [[⟨false,j⟩,⟨false,j⟩,⟨false,j⟩]]

theorem removed (j : ℕ) : (negative j).encode ∈ allFalse := by
  refine ⟨⟨negative j,rfl,Nat.zero_le _,?_⟩,
    (SAT.ThreeSAT.Syntax.encode_mem_language_iff _).mpr ?_⟩
  · simp [negative,SAT.CNF.eval,SAT.Clause.eval,SAT.Lit.eval,SAT.Assignment.get]
  · intro c h;rw [List.mem_singleton.mp h];rfl

def exampleWord := PanelFormula.formula.encode
theorem known : exampleWord ∈ unresolved allFalse := by
  rw [remainder easy_slice.2]
  refine ⟨(SAT.ThreeSAT.mem_language_iff_witness _).mpr ⟨_,PanelFormula.accepted⟩,?_⟩
  rintro ⟨⟨φ,code,_,ev⟩,_⟩
  have same : PanelFormula.formula=φ := SAT.CNF.encode_injective code
  subst φ
  have dead : SAT.CNF.eval [] PanelFormula.formula = false := by decide
  rw [dead] at ev;contradiction

theorem fixed_slice :
    allFalse ∈ P ∧ allFalse ∈ NP ∧ safe allFalse ∧
    (∀ j, (negative j).encode ∉ unresolved allFalse) ∧
    exampleWord ∈ unresolved allFalse ∧
    NPComplete (unresolved allFalse) ∧
    (∀ x, x ∈ SAT3 ↔ replaceOn allFalse exampleWord x ∈ unresolved allFalse) := by
  refine ⟨easy_slice.1,P_subset_NP easy_slice.1,easy_slice.2,fun j => ?_,known,
    still_complete easy_slice known,reduction easy_slice known⟩
  rw [remainder easy_slice.2]
  exact fun h => h.2 (removed j)

/-- Any successful selector, even if obtained from a hypothetical
fast algorithm, can preserve all the observed instants and eliminate
the exchange failure by retaining one representative. -/
theorem representative {x h : W} (f : represents x h) :
    repair x (fun b => b=h) ∧
    ∀ a, globalChange x all a ↔ a=h := by
  have m := (one_word _ _).mp f
  refine ⟨(unique_repair _ _).mpr (fun a => ?_),after m⟩
  exact ⟨fun e => e.symm ▸ m,fun top => (Thread.max_unique x).unique top m⟩

/-- Precise missing proposition, expressed as a single fixed language
or as the remaining witness after *each* possible safe P slice. -/
theorem open_target :
    (later ∉ P ↔ P≠NP) ∧ (unresolved allFalse ∉ P ↔ P≠NP) ∧
    ((∀ D, soundSlice D → (unresolved D).Nonempty) ↔ P≠NP) := by
  refine ⟨not_congr fixed_language,not_congr (dichotomy easy_slice).2.2,?_⟩
  constructor
  · intro allSlices eq
    have q : soundSlice SAT3 := ⟨eq.symm ▸ SAT.ThreeSAT.language_mem_NP,
      (safe_iff _).mpr (Set.Subset.refl _)⟩
    have bad := allSlices _ q
    rw [(dichotomy q).1.mpr rfl] at bad
    exact Set.not_nonempty_empty bad
  · intro ne D h
    apply Set.nonempty_iff_ne_empty.mpr
    intro empty
    apply ne
    exact (dichotomy h).2.2.mp (by rw [empty];exact empty_mem_P)

/-- The collapse premise and the fixed local sign difference are
compatible as a conditional implication: the same fixed h keeps the
diagonal and eliminates all strict advances. -/
theorem under_equality (eq : P=NP) :
    ∃ f ∈ FP, ∀ x, let h := f x
      represents x h ∧ repair x (fun b => b=h) ∧
      initial x h ∧ ¬further x h ∧
      localChange x all h ∧ globalChange x all h ∧ ¬conflict x h := by
  obtain ⟨f,ff,gives⟩ := selector_iff.mpr eq
  refine ⟨f,ff,fun x => ?_⟩
  have acts := gives x
  have m := (one_word _ _).mp acts
  have delta := (boundary _ _).mpr m
  exact ⟨acts,(representative acts).1,delta.1,delta.2,
    (interchanges _ _).1.mpr m.1,(interchanges _ _).2.1.mpr m,
    mt (conflict_iff _ _).mp delta.2⟩

end
end BarrierRoundTrip.Boundary
#print axioms BarrierRoundTrip.Boundary.fixed_slice
#print axioms BarrierRoundTrip.Boundary.representative
#print axioms BarrierRoundTrip.Boundary.open_target
#print axioms BarrierRoundTrip.Boundary.under_equality
