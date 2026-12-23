import ArityEntry

/-! The real length-bearing problem has one complete arity for all inputs, including no instances. Relative to the original SAT language the extra columns are only single-witness questions. -/
namespace KnotRoundTrip.Next.Scope.Arity
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v x y z w h : W}

theorem extension_fp {f : W → W} {j : W → ℕ}
    (eq : P=NP) (g : f∈FP) (k : UnaryFn j) :
    FPPred (fun z => extension (f z) (j z)) := by
  have u : FPPred (fun z => z∈rowLanguage) := exists_decisionFn_of_mem_P (eq.symm ▸ row_NP)
  refine (u.comp (mem_FP_pair g k.mem_FP)).of_iff fun _ => ?_
  simp only [rowLanguage,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,List.length_replicate]
theorem on_site (t : i<slots (arity x)) :
    Overall.supported (raw (arity x) (source x)).encode (2*i+1) true ↔ extension x i := by
  obtain ⟨e,rfl⟩ := all_questions t
  exact (Overall.semantic (typed _ (good _)) _ _).trans
    ((literalize e).trans (semantics e).symm)

def usable (x : W) (i : ℕ) (d : Bool) :=
  (i%2=0 ∧ Overall.supported x (i/2) d) ∨ (i%2≠0 ∧ (d=false ∨ extension x (i/2)))
theorem entry (g : live (source x)) (l : i<cells x) (d : Bool) :
    usable x i d ↔ Overall.supported (raw (arity x) (source x)).encode i d := by
  by_cases k : i%2=0
  · have u := even g (arity x) (i/2) d
    rw [show 2*(i/2)=i by omega] at u
    simpa [usable,k] using u.symm
  have q : 2*(i/2)+1=i := by omega
  cases d
  · have h := optional g (arity x) (i/2)
    rw [q] at h
    exact iff_of_true (.inr ⟨k,.inl rfl⟩) h
  have t : i/2<slots (arity x) := by
    change i<2*slots (arity x) at l
    omega
  have r := on_site t
  rw [q] at r
  simpa [usable,k] using r.symm

theorem usable_fp (eq : P=NP) (d : Bool) :
    FPPred (fun z => usable (pairFst z) (pairSnd z).length d) := by
  have y := UnaryFn.index.div (UnaryFn.const 2)
  have k := FPPred.eq (UnaryFn.index.mod (UnaryFn.const 2)) (UnaryFn.const 0)
  exact (k.and (Overall.entry_fp eq pairFst_mem_FP y d)).or
    (k.not.and ((FPPred.const (d=false)).or (extension_fp eq pairFst_mem_FP y)))
def tally (x : W) (d : Bool) := Assignment.ofFn (cells x) (fun i => decide (¬usable x i d))
theorem tally_fp (eq : P=NP) (d : Bool) : (fun x => tally x d)∈FP := by
  have v := (usable_fp eq d).not.flag_mem_FP
  unfold tally Assignment.ofFn
  apply bitwise_mem_FP (volume_fp arity_fp).mem_FP v
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
theorem data_fp (eq : P=NP) (d : Bool) : (fun x => data x d)∈FP := by
  have q : FPPred (fun x => x∈ThreeSAT.language) :=
    exists_decisionFn_of_mem_P (eq.symm ▸ ThreeSAT.language_mem_NP)
  refine mem_FP_of_eq (q.ite_mem_FP (tally_fp eq d) (volume_fp arity_fp).mem_FP) ?_
  intro z
  split
  next k =>
    apply List.ext_getElem
    · simp only [tally,Assignment.ofFn_length,size]
    intro i _ g
    have p := g.trans_eq (size z d)
    simp only [data,tally,Assignment.ofFn,List.getElem_map,List.getElem_range,
      entry ((live_source z).mpr k) p d]
  next k => exact (untrimmed k d).symm
theorem cost : word∈FP ↔ P=NP := by
  constructor
  · intro g
    have h : ThreeSAT.language ≤ₚ Elevator.Middle.language := ⟨_,g,fun x => (meaning x).symm⟩
    exact ThreeSAT.NPHard_language.P_eq_NP_of_mem_P (h.mem_P Elevator.Middle.in_P)
  exact fun eq => Overall.print_fp (data_fp eq _) (data_fp eq _)

end
end KnotRoundTrip.Next.Scope.Arity
