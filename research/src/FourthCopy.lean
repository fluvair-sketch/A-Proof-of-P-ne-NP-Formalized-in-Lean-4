import FourthLocal

/-! A single total FP program reconstitutes the entire arity-preserving question board on every promised input. The proof uses no estimate of the number of all solutions. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Tail
open Scope (Request satisfied)
variable {r : Request}

def single (x : W) (i : ℕ) (d : Bool) :=
  x.length+1 ≤ i ∨ near x ((i,d),(i,d),(i,d))
def row (x : W) (i : ℕ) := near x (Scope.ask (Scope.Arity.arity x) i)
def enabled (x : W) (i : ℕ) (d : Bool) :=
  (i%2=0 ∧ single x (i/2) d) ∨ (i%2≠0 ∧ (d=false ∨ row x (i/2)))
theorem entry_single (k : localEnough x) (i : ℕ) (d : Bool) :
    single x i d ↔ Overall.supported x i d := by
  by_cases l : i<x.length+1
  · rw [single,or_iff_right (not_le.mpr l),k.2 _ ⟨l,l,l⟩]
    simp only [accepts,Scope.satisfied,and_self,Overall.supported,l,true_implies]
  exact iff_of_true (.inl (le_of_not_gt l)) (Overall.tail k.1 _ (le_of_not_gt l) d)
theorem entry_row (k : localEnough x) (h : i<Scope.slots (Scope.Arity.arity x)) :
    row x i ↔ Scope.Arity.extension x i := by
  obtain ⟨t,rfl⟩ := Scope.all_questions h
  have f : inRange x (Scope.ask (Scope.Arity.arity x) (Scope.index t)) := by
    rw [Scope.decoded]
    exact ⟨t.1.1.isLt,t.2.1.1.isLt,t.2.2.1.isLt⟩
  rw [row,k.2 _ f];rfl
theorem read (v : localEnough x) (h : i<Scope.Arity.cells x) (d : Bool) :
    enabled x i d ↔ Scope.Arity.usable x i d := by
  have r : i/2<Scope.slots (Scope.Arity.arity x) := by
    change i<2*Scope.slots (Scope.Arity.arity x) at h
    omega
  rw [enabled,entry_single v,entry_row v r,Scope.Arity.usable]
theorem quick (d : Bool) : FPPred (fun z => enabled (pairFst z) (pairSnd z).length d) := by
  have y := UnaryFn.index.div (UnaryFn.const 2)
  have k := FPPred.eq (UnaryFn.index.mod (UnaryFn.const 2)) (UnaryFn.const 0)
  let w (z : W) := ((pairSnd z).length/2,d)
  have t : Scope.Token w := ⟨y,FPPred.const (d=true)⟩
  have a := testable pairFst_mem_FP (q:=fun z => (w z,w z,w z)) ⟨t,t,t⟩
  have p := (FPPred.le ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)) y).or a
  have j := testable pairFst_mem_FP
    (q:=fun z => Scope.ask (Scope.Arity.arity (pairFst z)) ((pairSnd z).length/2))
    (Scope.questions (Scope.Arity.arity_fp.comp pairFst_mem_FP) y)
  exact (k.and p).or (k.not.and ((FPPred.const (d=false)).or j))

def draft (x : W) (d : Bool) :=
  Assignment.ofFn (Scope.Arity.cells x) (fun i => decide (¬enabled x i d))
theorem draft_fp (d : Bool) : (fun x => draft x d)∈FP := by
  have g := Scope.volume_fp Scope.Arity.arity_fp
  unfold draft Assignment.ofFn
  apply bitwise_mem_FP g.mem_FP (quick d).not.flag_mem_FP
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
theorem accurate (v : localEnough x) (d : Bool) : draft x d=Scope.Arity.data x d := by
  apply List.ext_getElem
  · simp only [draft,Assignment.ofFn_length,Scope.Arity.size]
  intro i _ h
  have b := h.trans_eq (Scope.Arity.size _ _)
  simp only [draft,Scope.Arity.data,Assignment.ofFn,List.getElem_map,List.getElem_range,
    read v b,Scope.Arity.entry ((Scope.live_source _).mpr v.1) b d]
def project (x : W) := Overall.print (draft x false) (draft x true)
theorem project_fp : project∈FP := Overall.print_fp (draft_fp false) (draft_fp true)
theorem correct (v : localEnough x) : project x=Scope.Arity.word x := by
  rw [project,accurate v,accurate v];rfl
theorem left_cost : ∃ J∈FP, sync false J :=
  ⟨_,mem_FP_comp (fp false) project_fp,fun x => correct (local_left x)⟩

end Tail

end
end KnotRoundTrip.Next.Fourth
