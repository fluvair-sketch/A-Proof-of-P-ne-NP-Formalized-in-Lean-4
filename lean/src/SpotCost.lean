import SpotNoMap

/-! Computing the truth of this particular topological predicate
versus constructing a genuine representative of each projection.
This is a many-one statement about the COMPLETE middle input. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (width vertex zero)
open NameSwap (panel)
open scoped Classical
noncomputable section

def problem (s : Bool) : Language := {z | ∃! y, exceptional s z y}
def validZero : Language := {z | vertex (expand z) zero}

theorem knowsZero : validZero∈P := by
  have u : FPPred (fun z => z∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  apply FPPred.mem_P
  refine (u.comp (mem_FP_pair right_fast (constFn_mem_FP []))).of_iff fun z => ?_
  rw [mem_pairLang_pair,rightBoard,Inside.Channel.truth (valid _)]
  change ([]:W).length≤_ ∧ _ ↔ vertex (expand z) zero
  exact ⟨fun p => ⟨fun _ _ => rfl,p.2⟩,fun p => ⟨Nat.zero_le _,p.2⟩⟩

theorem problem_exact (s : Bool) (z : W) : z∈problem s ↔
    data z∈SAT.language ∧ z∈validZero := unique s z

theorem problem_complete (s : Bool) : NPComplete (problem s) := by
  let f := fun z => if z∈validZero then data z else Twin.impossible
  have c : FPPred (fun z => z∈validZero) := exists_decisionFn_of_mem_P knowsZero
  have p : f∈FP := c.ite_mem_FP (col_fp false) (constFn_mem_FP Twin.impossible)
  have e : problem s=f ⁻¹' SAT.language := by
    ext z;rw [problem_exact,Set.mem_preimage]
    by_cases h : z∈validZero <;> simp [f,h,Twin.no]
  refine ⟨?_,SAT.NPHard_language.of_reduction ⟨panel,NameSwap.panel_fp,fun x =>
    (active s x).symm⟩⟩
  rw [e]
  exact mem_NP_preimage p SAT.language_mem_NP

theorem criterion (s : Bool) :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ problem s∉P) ∧
    (problem s∈P ↔ P=NP) := by
  have u := problem_complete s
  have t : problem s∈P ↔ P=NP :=
    ⟨u.2.P_eq_NP_of_mem_P,fun e => e.symm ▸ u.1⟩
  exact ⟨Positive.Lap.r1_strength.trans (not_congr t).symm,t⟩

/-- Middle-only solution of the stated yes/no task, with an actual
right-hand witness on every YES. -/
def answerWord (z : W) := liftWord z (Shores.payload (LiftAnswers.solve z))
theorem answer_fp : answerWord∈FP := by
  have p := mem_FP_pair id_mem_FP (mem_FP_comp LiftAnswers.solve_fp Shape.payload_fp)
  refine mem_FP_of_eq (mem_FP_comp p produce_fp) fun z => ?_
  simp only [id_eq,Function.comp_apply,produce,pairFst_pair,pairSnd_pair,answerWord]

theorem solved (s : Bool) (z : W) :
    (ThreeSAT.Witness (emit s z) (answerWord z) ↔ asks z) ∧
    (ThreeSAT.Witness (text z) (answerWord z) ↔ asks z) ∧
    (∀ w, ThreeSAT.Witness (rightBoard z) w → forget z (liftWord z w)=w) := by
  have p : ThreeSAT.Witness (emit s z) (answerWord z) ↔ asks z := by
    refine ⟨fun t => (answer _ _).mp ((ThreeSAT.mem_language_iff_witness _).mpr ⟨_,t⟩),?_⟩
    intro h
    have a := (Thread.answer (LiftAnswers.selected z)).2.mpr ((Elevator.Middle.answer _).mpr h)
    exact (goes s a).1
  refine ⟨p,?_,fun w h => (goes s h).2⟩
  have e := same_answer s z (answerWord z)
  rw [show turn s (answerWord z)=answerWord z from (same_projection_word _ _ _).2] at e
  exact e.trans p

theorem verified (s : Bool) (f : W → W) (p : f∈FP) :
    pairLang (fun z w => ThreeSAT.Witness (f z) w)∈P ∧
    pairLang (fun z w => ThreeSAT.Witness (emit s z) w)∈P := by
  suffices general : ∀ g∈FP, pairLang (fun z w => ThreeSAT.Witness (g z) w)∈P from
    ⟨general _ p,general _ (fast _)⟩
  intro g q
  have u : FPPred (fun z => z∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  have d := Board.eq_fp id_mem_FP (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP)
  apply FPPred.mem_P
  refine (d.and (u.comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP q) pairSnd_mem_FP))).of_iff
    fun z => ?_
  rw [mem_pairLang_pair]
  constructor
  · rintro ⟨e,h⟩;exact ⟨_,_,e,h⟩
  rintro ⟨m,w,rfl,h⟩
  simp only [id_eq,pairFst_pair,pairSnd_pair,Function.comp_apply,true_and]
  exact h

end
end KnotRoundTrip.Next.Spot
