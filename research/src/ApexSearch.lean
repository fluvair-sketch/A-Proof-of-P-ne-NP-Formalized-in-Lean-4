import ApexWitness

/-! A triangle filler is one real finite ticket of the current
expanded board. A uniform selector exists iff P=NP, including
on the family where the outer P answer is always positive. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def top (p q s : Bool) (z w : Bits) := labelled p q z s true true false false true w
def check (p q s : Bool) : Language := {v |
  top p q s (pairFst (pairFst v)) (pairSnd v)}

theorem bit_fast (i : ℕ) (b : Bool) :
    FPPred (fun v => Overall.Expand.inside (pairFst (pairFst v))
      (Assignment.get (pairSnd v)) i=b) := by
  have h := (UnaryFn.const i).add (Overall.size_fp.comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP))
  cases b
  · exact (FPPred.getBit pairSnd_mem_FP h).not.of_iff (fun v => by
      simp [Overall.Expand.inside,skip,Assignment.get])
  exact FPPred.getBit pairSnd_mem_FP h
theorem cheap (p q s : Bool) : check p q s∈P := by
  have v : FPPred (fun u => u∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  have c := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) (fast p q)
  have w := v.comp (mem_FP_pair c pairSnd_mem_FP)
  apply FPPred.mem_P
  exact (w.and ((bit_fast 7 s).and ((bit_fast 8 true).and ((bit_fast 3 true).and
    ((bit_fast 0 false).and ((bit_fast 1 false).and (bit_fast 4 true))))))).of_iff
      fun x => by rw [mem_pairLang_pair];rfl

def task (p q : Bool) (z : Bits) := pair z (emit p q z)
theorem task_fp (p q : Bool) : task p q∈FP := mem_FP_pair id_mem_FP (fast p q)
theorem literal (p q s : Bool) (z w : Bits) :
    pair (task p q z) w∈check p q s ↔ top p q s z w := by
  simp only [check,Set.mem_ofPred_eq,task,pairFst_pair,pairSnd_pair]
def request (p q s : Bool) (R : Bits → Bits) :=
  ∀ z, Overall.clean z → canFill p q z s → top p q s z (R z)
theorem produce (eq : P=NP) (p q s : Bool) :
    ∃ R∈FP, request p q s R := by
  obtain ⟨R,v,g⟩ := ReturnSearch.selector eq (Polynomial.X+1) (cheap p q s)
  refine ⟨_,mem_FP_comp (task_fp p q) v,fun z ok h => ?_⟩
  obtain ⟨w,t⟩ := (fill_iff ok).mp h
  have b : (task p q z)∈polyExistsLang (Polynomial.X+1) (check p q s) := by
    refine mem_polyExistsLang.mpr ⟨w,?_,(literal _ _ _ _ _).mpr t⟩
    have f := ThreeSAT.witness_length_le _ _ t.1
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,task,pair_length];omega
  exact (literal _ _ _ _ _).mp (g _ b).2

def promised (R : Bits → Bits) :=
  ∀ x, x∈SAT.language → top false false true (Tandem.middle x) (R (Tandem.middle x))
theorem complete_case (x : Bits) :
    canFill false false (Tandem.middle x) true ↔ x∈SAT.language := by
  have h : Overall.clean (Tandem.middle x) := (Overall.viable _).mpr (Overall.yes x)
  rw [point h,Tandem.middle,Tandem.original]
  simp

theorem confirmed {R : Bits → Bits} (r : promised R) (x : Bits) :
    x∈SAT.language ↔ top false false true (Tandem.middle x) (R (Tandem.middle x)) := by
  refine ⟨r x,fun k => (complete_case x).mp ?_⟩
  exact (fill_iff ((Overall.viable _).mpr (Overall.yes x))).mpr ⟨_,k⟩

theorem exact_search : (∃ R∈FP, promised R) ↔ P=NP := by
  constructor
  · rintro ⟨R,p,g⟩
    have t := mem_FP_comp Tandem.start_fp (mem_FP_pair (task_fp false false) p)
    have red : SAT.language ≤ₚ check false false true :=
      ⟨_,t,fun x => (confirmed g x).trans (literal _ _ _ _ _).symm⟩
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (red.mem_P (cheap _ _ _))
  intro eq
  obtain ⟨R,v,g⟩ := produce eq false false true
  exact ⟨R,v,fun x h => g _ ((Overall.viable _).mpr (Overall.yes x)) ((complete_case x).mpr h)⟩

end
end KnotRoundTrip.Next.Shore.Apex.Gate
