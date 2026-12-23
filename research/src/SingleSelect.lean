import SingleWitness

/-! The only extra search is for a lower ticket at the marked
upper corner. The selector is run on the public board, never on
the original 3-CNF. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

def check (b : Bool) : Language :=
  {v | target (pairFst (pairFst v)) b (pairSnd v)}
theorem bit_fast (i : ℕ) (b : Bool) :
    FPPred (fun v => data (pairFst (pairFst v)) (Assignment.get (pairSnd v)) i=b) :=
  Gate.bit_fast (i+1) b
theorem mode_fast (b : Bool) :
    FPPred (fun v => Assignment.get (pairSnd v) (Overall.N (pairFst (pairFst v)))=b) := by
  have h := Overall.size_fp.comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  cases b
  · exact (FPPred.getBit pairSnd_mem_FP h).not.of_iff (fun v => by simp [Assignment.get])
  exact FPPred.getBit pairSnd_mem_FP h
theorem cheap (b : Bool) : check b∈P := by
  have v : FPPred (fun u => u∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  have c := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) fast
  have w := v.comp (mem_FP_pair c pairSnd_mem_FP)
  apply FPPred.mem_P
  exact (w.and ((mode_fast b).and ((bit_fast 7 true).and ((bit_fast 8 true).and
      ((bit_fast 3 true).and ((bit_fast 0 false).and ((bit_fast 1 false).and (bit_fast 4 true)))))))).of_iff
    fun x => by rw [mem_pairLang_pair];rfl

def task (z : Bits) := pair z (emit z)
theorem task_fp : task∈FP := mem_FP_pair id_mem_FP fast
theorem literal (z w : Bits) (b : Bool) :
    pair (task z) w∈check b ↔ target z b w := by
  simp only [check,Set.mem_ofPred_eq,task,pairFst_pair,pairSnd_pair]

def lower (R : Bits → Bits) :=
  ∀ z, Overall.clean z → Tandem.test z → target z false (R z)
theorem produce (eq : P=NP) : ∃ R∈FP, lower R := by
  obtain ⟨R,v,g⟩ := ReturnSearch.selector eq (Polynomial.X+1) (cheap false)
  refine ⟨_,mem_FP_comp task_fp v,fun z ok h => ?_⟩
  obtain ⟨w,t⟩ := (present ok).mpr h
  have k : task z∈polyExistsLang (Polynomial.X+1) (check false) := by
    refine mem_polyExistsLang.mpr ⟨w,?_,(literal _ _ _).mpr t⟩
    have f := ThreeSAT.witness_length_le _ _ t.1
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,task,pair_length];omega
  exact (literal _ _ _).mp (g _ k).2

variable {R : Bits → Bits}
theorem obligated (r : lower R) (x : Bits) :
    x∈SAT.language ↔ target (Tandem.middle x) false (R (Tandem.middle x)) := by
  have v : Overall.clean (Tandem.middle x) := (Overall.viable _).mpr (Overall.yes x)
  exact ⟨fun h => r _ v ((Tandem.original x).mpr h),
    fun k => (Tandem.original x).mp ((present v).mp ⟨_,k⟩)⟩
theorem exact_search : (∃ R∈FP, lower R) ↔ P=NP := by
  refine ⟨?_,produce⟩
  rintro ⟨R,p,g⟩
  have t := mem_FP_comp Tandem.start_fp (mem_FP_pair task_fp p)
  have red : SAT.language ≤ₚ check false :=
    ⟨_,t,fun x => (obligated g x).trans (literal _ _ _).symm⟩
  exact SAT.NPHard_language.P_eq_NP_of_mem_P (red.mem_P (cheap _))

end
end KnotRoundTrip.Next.Shore.Apex.Single
