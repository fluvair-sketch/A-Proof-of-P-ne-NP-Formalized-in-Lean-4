import PaperBoard

/-! Compare the two interfaces on exactly the original NP-complete
language. Reading the old suffix from the previous interface is FP.
After canonicalization only the defined responses survive. -/
namespace Elevator.Paper
open Complexity Complexity.SAT Middle
open scoped Classical
noncomputable section

theorem carried (z : W) : pairSnd (Middle.compress z)=pairSnd z :=
  (same_question z).1

theorem inspect_old (q t : W) : pairSnd (Middle.compress (pair q t))=t := by
  rw [carried,pairSnd_pair]

theorem computed (z : W) : summary (Middle.compress z)=whole z := by
  have a : state (Middle.compress z)=initial z := board_state _ _
  have b : mode (Middle.compress z)=mode z := by rw [mode,carried];rfl
  have c (s) : col s (Middle.compress z)=col s z := by simp only [col,carried]
  have v (t : Bool) : allow (summary (Middle.compress z)).2.1 t=allow (whole z).2.1 t := by
    apply Bool.eq_iff_iff.mpr
    rw [summary,whole,bits,bits]
    simp only [viable,size,taskAt,a,b,c]
  refine Prod.ext a (Prod.ext (Prod.ext (v false) (v true)) (Bool.eq_iff_iff.mpr ?_))
  rw [summary,whole,third,third,a,b]

def normal (z : W) := print (summary z)
theorem normal_form (z : W) : normal (Middle.compress z)=compressAll z :=
  congrArg print (computed z)
theorem idempotent (z : W) : normal (normal z)=normal z :=
  congrArg print (restore (legal _ _))

theorem feasible (b : Bool) : FPPred (fun z => viable (state z) z b) := by
  have each := exists_bool_fp
    (R:=fun z t => fits (pairFst z) (pairSnd z).length b t) (fits_fp b)
  apply ((flag_fp b).and (FPPred.forall_lt size_fp each)).of_iff
  intro z
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate,viable,Paper.row,fits]

theorem flexible_fp : FPPred (fun z => flexible (state z) (mode z)) := by
  apply (mode_fp.not.and ((flag_fp false).and (flag_fp true))).of_iff
  intro z
  unfold flexible
  generalize state z=m
  generalize mode z=d
  rcases m with ⟨u,v⟩
  revert u v d;decide

theorem negative {A : W → Prop} [DecidablePred A] (p : FPPred A) :
    (fun z => [!(decide (A z))])∈FP := by
  apply mem_FP_of_eq p.not.flag_mem_FP
  intro z
  by_cases e : A z <;> simp [e]

theorem normal_fp : normal∈FP := by
  have lhs := Cobham.appendFn_mem_FP (negative (feasible false)) (constFn_mem_FP [false])
  have rhs := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (feasible true).flag_mem_FP
  have j := mem_FP_pair (negative flexible_fp) (mem_FP_pair lhs rhs)
  have p := board_fp (flag_fp false) (flag_fp true) j
  apply mem_FP_of_eq p
  intro z
  have m : (decide (allow (state z) false=true),decide (allow (state z) true=true))=state z := by
    generalize state z=s
    rcases s with ⟨x,y⟩;cases x <;> cases y <;> rfl
  rw [m];rfl

theorem cost : compressAll∈FP ↔ P=NP := by
  constructor
  · intro p
    have r : Middle.original ≤ₚ Middle.language := ⟨_,p,truth⟩
    exact independent_result.1.2.P_eq_NP_of_mem_P (r.mem_P in_P)
  · intro eq
    exact mem_FP_of_eq (mem_FP_comp (compress_fp eq) normal_fp) (normal_form)

theorem self_contained :
    (compressAll∈FP ↔ P=NP) ∧ Middle.language∈P ∧ leftBoard∈FP ∧ rightBoard∈FP ∧
    ∀ z, let w := compressAll z; (z∈Middle.original ↔ w∈Middle.language) ∧
      (z∈Middle.original ↔ rightBoard w∈ThreeSAT.language) ∧
      (∀ b, PNP.PrefixLanguage.Live (leftBoard w) [b] ↔ Left z b) ∧
      ∀ b xs, anchor z b xs ↔ responds (summary w) b xs :=
  ⟨cost,in_P,left_fast,right_fast,fun z => (full z).2⟩

end
end Elevator.Paper
#print axioms Elevator.Paper.inspect_old
#print axioms Elevator.Paper.normal_fp
#print axioms Elevator.Paper.self_contained
