import ClockRepair

/-! The issue can be confined to ONE switch, not a challenge over all
programs or all addresses. Only the all-zero witness may be removed.
We ask for the original projected answers at all prescribed instants
and for interchange solely at the first two instants, 0 and 1. -/
namespace BarrierRoundTrip.Boundary
open Complexity
open Thread (candidate best)
open Shores (repeated SAT3)
open Stars (W)
open scoped Classical
noncomputable section

def toggle (x : W) (keep : Prop) : Pool :=
  fun b => candidate x b ∧ (b≠repeated x false ∨ keep)

def atZero (x : W) (R : Pool) :=
  localChange x R (repeated x false) ↔ globalChange x R (repeated x false)

def firstTwo (x : W) (keep : Prop) :=
  preserves x (toggle x keep) ∧ atZero x (toggle x keep)

theorem same_inputs (x : W) (keep : Prop) :
    preserves x (toggle x keep) ↔ (x ∉ SAT3 → keep) := by
  obtain ⟨h,m,_⟩ := Thread.max_unique x
  have only : h=repeated x false ↔ x ∉ SAT3 := by
    constructor
    · intro eq sat
      have e := (Thread.answer m).1.mpr sat
      rw [eq,Shores.repeated_side] at e;contradiction
    · intro no;exact (Thread.max_unique x).unique m (Thread.zero_case no)
  rw [enough m,toggle,and_iff_right m.1,ne_eq,only]
  exact or_iff_not_imp_left.trans (by simp)

theorem one_switch (x : W) (keep : Prop) :
    firstTwo x keep ↔ (keep ↔ x ∉ SAT3) := by
  have here : localChange x (toggle x keep) (repeated x false) ↔ keep := by
    simp [before,toggle,Thread.fallback]
  have whenValid (p : preserves x (toggle x keep)) :
      globalChange x (toggle x keep) (repeated x false) ↔ x ∉ SAT3 :=
    (unchanged p _).trans ((interchanges _ _).2.1.symm.trans (sample x).2.1)
  refine ⟨fun ⟨p,r⟩ => here.symm.trans (r.trans (whenValid p)),fun ok => ?_⟩
  have p := (same_inputs _ _).mpr ok.mpr
  exact ⟨p,here.trans (ok.trans (whenValid p).symm)⟩

/-- With no change to any existential answer, omitting the zero
witness changes the order test whenever one larger candidate exists. -/
theorem two_presentations {x : W} (sat : x ∈ SAT3) :
    preserves x (toggle x False) ∧
    ¬atZero x all ∧ atZero x (toggle x False) ∧
    (∀ a i, projection x all a i=projection x (toggle x False) a i) ∧
    (∀ b, b≠repeated x false → (toggle x False b ↔ candidate x b)) := by
  have keep := (one_switch x False).mpr (iff_of_false id (fun h => h sat))
  refine ⟨keep.1,fun e => (sample x).2.2.mpr sat (propext e),keep.2,?_,?_⟩
  · exact fun a i => propext (keep.1 a i).symm
  · intro b ne; simp [toggle,ne]

theorem concrete_change :
    ∃ x, x ∈ SAT3 ∧ preserves x (toggle x False) ∧ ¬atZero x all ∧
      atZero x (toggle x False) := by
  have sat : PanelFormula.formula.encode ∈ SAT3 :=
    (SAT.ThreeSAT.mem_language_iff_witness _).mpr ⟨_,PanelFormula.accepted⟩
  obtain ⟨p,q,r,_⟩ := two_presentations sat
  exact ⟨_,sat,p,q,r⟩

/-- No bound on what happens at any other address is requested.
Exactly one instruction on a fixed public bit remains. -/
def oneGate (C : Set Language) := ∃ L ∈ C, ∀ x, firstTwo x (x ∈ L)

theorem one_language (C : Set Language) : oneGate C ↔ SAT3ᶜ ∈ C := by
  constructor
  · rintro ⟨L,h,p⟩
    have e : L=SAT3ᶜ := Set.ext fun x => (one_switch x _).mp (p x)
    exact e ▸ h
  · exact fun h => ⟨_,h,fun x => (one_switch x _).mpr Iff.rfl⟩

theorem single_target :
    oneGate coNP ∧ (oneGate NP ↔ NP=coNP) ∧ (oneGate P ↔ P=NP) ∧
    (oneGate P ↔ later ∈ P) ∧ (oneGate P ↔ definable P) := by
  have cn : oneGate coNP := (one_language _).mpr
    (mem_complClass.mpr (by rw [compl_compl];exact SAT.ThreeSAT.language_mem_NP))
  have np : oneGate NP ↔ NP=coNP := by
    have co : NPComplete SAT3 := ⟨SAT.ThreeSAT.language_mem_NP,SAT.ThreeSAT.NPHard_language⟩
    rw [one_language,← co.mem_coNP_iff_NP_eq_coNP]
    exact mem_complClass.symm
  have p : oneGate P ↔ P=NP := by
    rw [one_language]
    constructor
    · intro no
      have yes := P_compl no
      rw [compl_compl] at yes
      exact SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P yes
    · exact fun eq => P_compl (show SAT3 ∈ P from eq.symm ▸ SAT.ThreeSAT.language_mem_NP)
  exact ⟨cn,np,p,p.trans fixed_language.symm,p.trans deterministic.symm⟩

/-- P contained in NP lets the verifier use a positive selection
certificate. It does not produce a negative witness for the other
branch. This one fixed positive relation already suffices. -/
theorem one_decider :
    P ⊆ NP ∧ direct ∈ P ∧ direct ∈ NP ∧ NPComplete later ∧ later ⊂ direct ∧
    (later ∈ P ↔ P=NP) ∧ (Selector ↔ later ∈ P) ∧
    ((∀ x, commutes x all) → False) := by
  refine ⟨P_subset_NP,easy,p_into_np,complete,proper,fixed_language,
    selector_iff.trans fixed_language.symm,fun allInputs => ?_⟩
  obtain ⟨x,sat,_,_,_⟩ := concrete_change
  exact (all_iff x).mp (allInputs x) sat

end
end BarrierRoundTrip.Boundary
#print axioms BarrierRoundTrip.Boundary.one_switch
#print axioms BarrierRoundTrip.Boundary.concrete_change
#print axioms BarrierRoundTrip.Boundary.single_target
#print axioms BarrierRoundTrip.Boundary.one_decider
