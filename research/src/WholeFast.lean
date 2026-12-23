import WholeTruth

/-! Complexity of the simultaneous compression itself. Only the
support questions use the collapse hypothesis. The second leg
does not inherit that hypothesis or any private copy of x. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

def query (b : Bool) : Language :=
  {z | supported (pairFst z) (pairSnd z).length b}
def check (b : Bool) : Language := {z |
  ThreeSAT.Witness (pairFst (pairFst z)) (pairSnd z) ∧
  ((pairSnd (pairFst z)).length<(pairFst (pairFst z)).length+1 →
    Assignment.get (pairSnd z) (pairSnd (pairFst z)).length=b)}

theorem check_P (b : Bool) : check b∈P := by
  have x := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have i := UnaryFn.index.comp pairFst_mem_FP
  have w : FPPred (fun a => a∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  have t := w.comp (mem_FP_pair x pairSnd_mem_FP)
  have v := FPPred.lt i ((UnaryFn.length x).add (UnaryFn.const 1))
  have f : FPPred (fun z => Assignment.get (pairSnd z) (pairSnd (pairFst z)).length=b) := by
    cases b
    · exact (FPPred.getBit pairSnd_mem_FP i).not.of_iff fun _ => by simp [Assignment.get]
    exact FPPred.getBit pairSnd_mem_FP i
  apply FPPred.mem_P
  exact (t.and (v.not.or f)).of_iff fun _ => by rw [mem_pairLang_pair,←imp_iff_not_or];rfl

theorem query_NP (b : Bool) : query b∈NP := by
  apply mem_NP_of_linear_witness (check_P b)
  intro z
  simp only [query,check,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,supported]
  constructor
  · rintro ⟨w,t,f⟩
    exact ⟨w,(ThreeSAT.witness_length_le _ _ t).trans (Nat.succ_le_succ (pairFst_length_le _)),t,f⟩
  rintro ⟨w,_,t,f⟩;exact ⟨w,t,f⟩

theorem entry_fp {X : W → W} {J : W → ℕ} (e : P=NP) (h : X∈FP) (q : UnaryFn J) (b : Bool) :
    FPPred (fun z => supported (X z) (J z) b) := by
  have t : FPPred (fun z => z∈query b) := exists_decisionFn_of_mem_P (e.symm ▸ query_NP _)
  refine (t.comp (mem_FP_pair h q.mem_FP)).of_iff fun z => ?_
  simp only [query,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem has_later (e : P=NP) : FPPred (fun z =>
    ∃ j<(pairFst z).length+1, (pairSnd z).length≤j ∧ ¬both (pairFst z) j) := by
  have t := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have q := ((entry_fp e t UnaryFn.index false).and (entry_fp e t UnaryFn.index true)).not
  have p := (FPPred.le (UnaryFn.index.comp pairFst_mem_FP) UnaryFn.index).and q
  refine (FPPred.exists_lt ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)) p).of_iff
    fun _ => ?_
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,both]

theorem count_fp (e : P=NP) : UnaryFn count := by
  have t : FPPred (fun z => z∈ThreeSAT.language) :=
    exists_decisionFn_of_mem_P (e.symm ▸ ThreeSAT.language_mem_NP)
  have n := (UnaryFn.length id_mem_FP).add (UnaryFn.const 1)
  have p := n.count (has_later e)
  refine (UnaryFn.ite t p (UnaryFn.const 1)).of_eq fun z => ?_
  by_cases f : z∈ThreeSAT.language
  · rw [ite_eq_left f]
    have b := bound z
    have k : ((Finset.range (z.length+1)).filter
         (fun i => ∃ j<z.length+1, i≤j ∧ ¬both z j))=Finset.range (count z) := by
      ext i
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,←early f i]
      exact and_iff_right_of_imp (fun p => p.trans_le b)
    simp only [pairFst_pair,pairSnd_pair,List.length_replicate,id_eq,k,Finset.card_range]
  rw [ite_eq_right f,count,dite_eq_right f]

theorem column_fp (e : P=NP) (b : Bool) : column b∈FP := by
  have t := (entry_fp e pairFst_mem_FP UnaryFn.index b).not.flag_mem_FP
  unfold column Assignment.ofFn
  apply bitwise_mem_FP (count_fp e).mem_FP t
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]

theorem print_fp {f g : W → W} (p : f∈FP) (t : g∈FP) :
    (fun z => print (f z) (g z))∈FP := by
  have q := mem_FP_pair (constFn_mem_FP (Elevator.Middle.wire (Elevator.Middle.one false)))
    (mem_FP_pair (constFn_mem_FP [false]) (mem_FP_pair p t))
  exact q

theorem cost : compress∈FP ↔ P=NP := by
  constructor
  · intro h
    have r : ThreeSAT.language ≤ₚ Elevator.Middle.language :=
      ⟨compress,h,fun x => (verdict x).symm⟩
    exact ThreeSAT.NPHard_language.P_eq_NP_of_mem_P (r.mem_P Elevator.Middle.in_P)
  intro e
  exact print_fp (column_fp e _) (column_fp e _)
end
end KnotRoundTrip.Next.Overall
