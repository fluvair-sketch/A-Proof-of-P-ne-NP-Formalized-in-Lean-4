import MiddleBlind
import MiddleCriterion

/-!
Keep the *same public question*, namely a shared direction, and
change just the first column of the first request. The compiler
always adds the same redundant clause mentioning variable 1.
The resulting ordinary SAT word is completely visible.
-/
namespace Elevator.FullBoard
open Complexity Complexity.SAT Middle
open scoped Classical
noncomputable section

def col (b : Bool) (r : ℕ) := b :: List.replicate r true
def input (r : ℕ) (b : Bool) := question both true (col b r) (col false r)
def mark : CNF := [[⟨true,0⟩,⟨false,0⟩,⟨true,1⟩]]
def produce (z : Middle.W) := mark ++ expand z
def output (r : ℕ) (b : Bool) := produce (input r b)

theorem fast : (fun z => (produce z).encode)∈FP := by
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP mark.encode) generate)
  intro z;rw [produce,CNF.encode_append]

theorem exact3 (z : Middle.W) : (produce z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with a|b
  · rw [List.mem_singleton.mp a];rfl
  · exact valid z _ b

theorem truth (z : Middle.W) : (produce z).encode∈ThreeSAT.language ↔ asks z := by
  have taut (x : Middle.W) : CNF.eval x mark=true := by
    simp only [mark,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,Lit.eval]
    cases Assignment.get x 0 <;> simp
  rw [← answer z,ThreeSAT.encode_mem_language_iff,ThreeSAT.encode_mem_language_iff,
    and_iff_right (exact3 _),and_iff_right (valid _)]
  simp only [CNF.Satisfiable,produce,suite,taut,true_and]

theorem later (b : Bool) {r i : ℕ} (lt : i<r) :
    request (col b r) (col false r) (i+1)=(true,true) := by
  simp [request,col,Middle.read,lt]

theorem opposite (r : ℕ) (hr : 0<r) (b : Bool) :
    (output r b).encode∈ThreeSAT.language ↔ b=true := by
  rw [output,truth,input,shared]
  have len : (col b r).length=r+1 := by simp [col]
  have head : request (col b r) (col false r) 0=(b,false) := rfl
  constructor
  · rintro ⟨d,_,ok⟩
    have first := ok 0 (by omega)
    have next := ok 1 (by omega)
    rw [head] at first
    rw [later b (i:=0) hr] at next
    cases b <;> cases d <;> first | rfl | exact (first rfl).elim | exact (next rfl).elim
  · rintro rfl
    refine ⟨true,rfl,fun i h => ?_⟩
    cases i with
    | zero => rw [head];decide
    | succ i => rw [later _ (by omega)];decide

def front (b : Bool) := mark ++ (guards both 0 ++ row both (b,false) 0)
def repeatRows (r : ℕ) : CNF := (List.range r).flatMap fun _ => row both (true,true) 0

theorem pattern (r : ℕ) (b : Bool) : output r b=front b++repeatRows r := by
  have info := parse both true (col b r) (col false r)
  let z := input r b
  have left : state z=both := info.1
  have modeEq : mode z=true := info.2.1
  have count : size z=r+1 := info.2.2.1.trans (by simp [col])
  have atRow (i : ℕ) : taskAt z i=request (col b r) (col false r) i := info.2.2.2 i
  have ix (i : ℕ) : index z i=0 := by rw [index,ite_eq_left modeEq]
  have first : block z 0=row both (b,false) 0 := by rw [block,left,ix,atRow];rfl
  have rest : ((List.range r).map Nat.succ).flatMap (block z)=repeatRows r := by
    rw [List.flatMap_map,repeatRows]
    have aux (l : List ℕ) (bound : ∀ i∈l, i<r) :
        l.flatMap (block z ∘ Nat.succ)=l.flatMap (fun _ => row both (true,true) 0) := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        have e : block z (i+1)=row both (true,true) 0 := by
          rw [block,left,ix,atRow,later b (bound i List.mem_cons_self)]
        rw [List.flatMap_cons,List.flatMap_cons,Function.comp_apply,e,
          ih (fun j h => bound j (List.mem_cons_of_mem _ h))]
    exact aux _ fun _ h => List.mem_range.mp h
  change mark++expand z=_
  rw [expand,left,count,List.range_succ_eq_map,List.flatMap_cons,first,rest,front]
  simp only [List.append_assoc]

theorem front_length (b : Bool) : (front b).encode.length=86 := by
  cases b <;> rfl
theorem row_length (r : ℕ) : (repeatRows r).encode.length=42*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have step : repeatRows (r+1)=repeatRows r++row both (true,true) 0 := by
      rw [repeatRows,List.range_succ,List.flatMap_append,List.flatMap_singleton];rfl
    rw [step,CNF.encode_append,List.length_append,ih,
      show (row both (true,true) 0).encode.length=42 by rfl,Nat.mul_succ]

theorem length (r : ℕ) (b : Bool) :
    (output r b).encode.length = 86+42*r := by
  rw [pattern,CNF.encode_append,List.length_append,front_length,row_length]

theorem read72 (r : ℕ) (b : Bool) :
    (output r b).encode[72]?.getD false=b := by
  rw [pattern,CNF.encode_append,List.getElem?_append_left (by rw [front_length];decide)]
  cases b <;> rfl

theorem visible : ∃ D : Language, D∈P ∧ ∀ r>0, ∀ b,
    (output r b).encode∈D ↔ (output r b).encode∈ThreeSAT.language := by
  have test := FPPred.getBit id_mem_FP (UnaryFn.const 72)
  refine ⟨_,FPPred.mem_P test,fun r h b => ?_⟩
  change (output r b).encode[72]?.getD false=true ↔ _
  rw [read72,opposite _ h]

end
end Elevator.FullBoard
#print axioms Elevator.FullBoard.fast
#print axioms Elevator.FullBoard.truth
#print axioms Elevator.FullBoard.opposite
#print axioms Elevator.FullBoard.read72
#print axioms Elevator.FullBoard.visible
