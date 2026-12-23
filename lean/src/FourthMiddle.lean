import FourthCost

/-! All rows of the exact length-bearing board are produced by a single FP map on the gated family, including the data rows outside the actual assignment. There is no assumption P=NP here. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {d : Bool}
def request (z : W) (i : ℕ) (d : Bool) :=
  (i%2=0 ∧ one z (i/2) d) ∨ (i%2≠0 ∧ (d=false ∨ testRow z (i/2)))
theorem row_correct (h : i<Scope.slots (Scope.Arity.arity (text z))) :
    testRow z i ↔ Scope.Arity.extension (text z) i := by
  obtain ⟨t,rfl⟩ := Scope.all_questions h
  have f : fits z (Scope.ask (Scope.Arity.arity (text z)) (Scope.index t)) := by
    rw [Scope.decoded]
    exact ⟨t.1.1.isLt,t.2.1.1.isLt,t.2.2.1.isLt⟩
  rw [testRow,←covering f,supported f];rfl
theorem one_correct (z : W) (i : ℕ) (d : Bool) :
    one z i d ↔ Overall.supported (text z) i d := by
  by_cases k : i<(text z).length+1
  · have f : fits z ((i,d),(i,d),(i,d)) := ⟨k,k,k⟩
    rw [one,or_iff_right (not_le.mpr k),←covering f,supported f]
    simp only [real,Scope.satisfied,and_self,Overall.supported,k,true_implies]
  exact iff_of_true (.inl (le_of_not_gt k)) (Overall.tail (live z) _ (le_of_not_gt k) d)
theorem correct (h : i<Scope.Arity.cells (text z)) (d : Bool) :
    request z i d ↔ Scope.Arity.usable (text z) i d := by
  have r : i/2<Scope.slots (Scope.Arity.arity (text z)) := by
    change i<2*Scope.slots (Scope.Arity.arity (text z)) at h
    omega
  rw [request,one_correct,row_correct r,Scope.Arity.usable]

theorem request_fp (d : Bool) : FPPred (fun u => request (pairFst u) (pairSnd u).length d) := by
  have y := UnaryFn.index.div (UnaryFn.const 2)
  have k := FPPred.eq (UnaryFn.index.mod (UnaryFn.const 2)) (UnaryFn.const 0)
  exact (k.and (one_fp pairFst_mem_FP y d)).or
    (k.not.and ((FPPred.const (d=false)).or (row_fp pairFst_mem_FP y)))
def column (z : W) (d : Bool) := Assignment.ofFn (Scope.Arity.cells (text z))
  (fun i => decide (¬request z i d))
theorem column_fp (d : Bool) : (fun z => column z d)∈FP := by
  have g := (Scope.volume_fp Scope.Arity.arity_fp).comp text_fp
  unfold column Assignment.ofFn
  apply bitwise_mem_FP g.mem_FP (request_fp d).not.flag_mem_FP
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
theorem same_column (z : W) (d : Bool) : column z d=Scope.Arity.data (text z) d := by
  apply List.ext_getElem
  · simp only [column,Assignment.ofFn_length,Scope.Arity.size]
  intro i _ h
  have b := h.trans_eq (Scope.Arity.size _ _)
  simp only [column,Scope.Arity.data,Assignment.ofFn,List.getElem_map,List.getElem_range,
    correct b,Scope.Arity.entry ((Scope.live_source _).mpr (live z)) b d]
theorem incoming : (fun z => Scope.Arity.word (text z))∈FP := by
  refine mem_FP_of_eq (Overall.print_fp (column_fp false) (column_fp true)) fun z => ?_
  rw [same_column,same_column];rfl
def middle (x : W) := Scope.Arity.word (input x)
theorem first_fp : middle∈FP := by
  have r := mem_FP_comp Tandem.start_fp incoming
  exact r
theorem asked (x : W) : Elevator.Middle.asks (middle x) :=
  (Scope.Arity.meaning (input x)).mpr (positive x)
theorem reads (x : W) (d : Bool) :
    Scope.same (Scope.reverse d (middle x)) (board (Tandem.middle x)) := by
  have h := Scope.Arity.reconstructed (input x)
  rw [input,represents] at h
  exact fun a => (Scope.reverses d (middle x) a).trans (h a)

end
end KnotRoundTrip.Next.Fourth
