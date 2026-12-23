import OpenStars

/-! Distinguish the complexity of one address from that of selecting an
address. Even the zero-bit slice gives a complete one-address test. -/
namespace BarrierRoundTrip.Stars
open Complexity LivePairs SecondExchange
open scoped Classical
noncomputable section

def incident : Language := {z | live (pairFst z) (pairSnd z)}
def emptyAt : Language := {z | vertex (pairFst z) (pairSnd z) ∧ ¬live (pairFst z) (pairSnd z)}

theorem at_pair (y a : W) : pair y a ∈ incident ↔ live y a := by
  simp only [incident,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem incident_np : incident ∈ NP := by
  let V : Language := {t | edge (pairFst (pairFst t)) (pairSnd (pairFst t)) (pairSnd t)}
  have y := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have easy : V ∈ P :=
    FPPred.mem_P ((vertex_fp y a).and (extension_fp y a pairSnd_mem_FP))
  have eq : incident = polyExistsLang (Polynomial.X+1) V := by
    ext z
    simp only [incident,live,Set.mem_ofPred_eq,mem_polyExistsLang,V,pairFst_pair,pairSnd_pair,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    constructor
    · rintro ⟨w,h⟩
      have le : w.length ≤ (pairFst (pairFst z)).length + 1 :=
        SAT.ThreeSAT.witness_length_le _ _ h.2.1
      exact ⟨w,le.trans (Nat.succ_le_succ ((pairFst_length_le _).trans
        (pairFst_length_le z))),h⟩
    · rintro ⟨w,_,h⟩;exact ⟨w,h⟩
  rw [eq]
  exact exists_bound _ easy

theorem empty_conp : emptyAt ∈ coNP := by
  have eq : emptyAt = polyForallLang (Polynomial.X+1) check := by
    ext z
    simp only [emptyAt,live,edge,Set.mem_ofPred_eq,mem_polyForallLang,check,pairFst_pair,pairSnd_pair,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    constructor
    · rintro ⟨ok,no⟩ w _
      exact ⟨ok,fun h => no ⟨w,ok,h⟩⟩
    · intro all
      refine ⟨(all [] (Nat.zero_le _)).1,?_⟩
      rintro ⟨w,_,h⟩
      have le : w.length ≤ (pairFst (pairFst z)).length + 1 :=
        SAT.ThreeSAT.witness_length_le _ _ h.1
      have bound := le.trans (Nat.succ_le_succ ((pairFst_length_le _).trans (pairFst_length_le z)))
      exact (all w bound).2 h
  rw [eq,← CoLevel.pi_one,PiP_one]
  exact ⟨_,_,check_P,rfl⟩

theorem pin (z : W) :
    vertex (Pinned.input z) [] ∧ (live (Pinned.input z) [] ↔ z ∈ SAT.language) := by
  have v : vertex (Pinned.input z) [] := by rw [vertex,Pinned.input,pairFst_pair];rfl
  refine ⟨v,?_⟩
  obtain ⟨φ,code,three⟩ := Lift.canonical z
  have sat : z ∈ SAT.language ↔ SAT.ThreeSAT.reduction z ∈ SAT.ThreeSAT.language :=
    SAT.ThreeSAT.mem_language_iff_reduction_mem z
  rw [code,SAT.ThreeSAT.encode_mem_language_iff,and_iff_right three] at sat
  have eq : live (Pinned.input z) [] ↔
      PNP.PrefixLanguage.Live (Pinned.out φ).encode (PanelFormula.candidate Pinned.switch) := by
    simp only [live,edge,v,true_and]
    simp only [Pinned.input,pairFst_pair,Pinned.instance_eq code,stem,List.append_nil]
    rfl
  rw [eq,Pinned.live_main φ three,Pinned.switch,sat]
  simp [Weave.OddCube.origin]

theorem one_address : NPComplete incident ∧ coNPComplete emptyAt := by
  have fp := mem_FP_pair Pinned.input_fp (constFn_mem_FP [])
  refine ⟨⟨incident_np,SAT.NPHard_language.of_reduction ⟨_,fp,fun z => ?_⟩⟩,
    ⟨empty_conp,SAT.NPHard_language.compl.of_reduction ⟨_,fp,fun z => ?_⟩⟩⟩
  · exact (pin z).2.symm.trans (at_pair _ _).symm
  · simp only [emptyAt,Set.mem_ofPred_eq,Set.mem_compl_iff,pairFst_pair,pairSnd_pair,
      (pin z).1,(pin z).2,true_and]

theorem all_incident : isolatedᶜ ∈ PiP 2 ∧ ∀ T ∈ PiP 2, T ≤ₚ isolatedᶜ := by
  constructor
  · rw [PiP,mem_complClass,compl_compl]
    exact complete.1
  · intro T t
    have red := (complete.2 Tᶜ (mem_complClass.mp t)).compl
    rwa [compl_compl] at red

end
end BarrierRoundTrip.Stars
#print axioms BarrierRoundTrip.Stars.one_address
#print axioms BarrierRoundTrip.Stars.all_incident
