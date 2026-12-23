import MiddleQuestion

/-! Expanding a completely visible P board into a standalone 3-SAT
formula. Local mode has one bit per address. Shared mode uses exactly
the same bit for the left ticket and every right row. -/
namespace Elevator.Middle
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

def clause (idx : ℕ) (x y z : Bool) : Clause := [⟨x,idx⟩,⟨y,idx⟩,⟨z,idx⟩]
def guards (m : State) (idx : ℕ) : CNF :=
  [clause idx true true (!m.1),clause idx false false m.2]
def row (m : State) (a : Slot) (idx : ℕ) := guards m idx ++ [clause idx a.1 a.2 a.2]
def index (z : W) (i : ℕ) : ℕ := if mode z then 0 else i+1
def block (z : W) (i : ℕ) := row (state z) (taskAt z i) (index z i)
def expand (z : W) := guards (state z) 0 ++ (List.range (size z)).flatMap (block z)

theorem valid (z : W) : (expand z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with init|m
  · simp only [guards,List.mem_cons,List.not_mem_nil,or_false] at init
    rcases init with rfl|rfl <;> rfl
  · obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp m
    simp only [block,row,guards,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with (rfl|rfl)|rfl <;> rfl

theorem guard_eq (m : State) (j : ℕ) (x : W) :
    CNF.eval x (guards m j)=true ↔ allow m (Assignment.get x j)=true := by
  rcases m with ⟨a,b⟩
  simp only [guards,clause,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,List.any_nil,Lit.eval]
  generalize Assignment.get x j = t
  revert a b t;decide

theorem suite (c d : CNF) (x : W) :
    CNF.eval x (c++d)=true ↔ CNF.eval x c=true ∧ CNF.eval x d=true := by
  rw [CNF.eval,List.all_append,Bool.and_eq_true];rfl

theorem row_eq (m : State) (a : Slot) (j : ℕ) (x : W) :
    CNF.eval x (row m a j)=true ↔
      allow m (Assignment.get x j)=true ∧ a≠lost (Assignment.get x j) := by
  rw [row,suite,guard_eq]
  apply and_congr_right
  intro _
  simp only [clause,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,List.any_nil,Lit.eval]
  generalize Assignment.get x j = t
  revert a t;decide

theorem formula (z : W) (x : W) :
    CNF.eval x (expand z)=true ↔ allow (state z) (Assignment.get x 0)=true ∧
    ∀ i<size z, allow (state z) (Assignment.get x (index z i))=true ∧
      taskAt z i≠lost (Assignment.get x (index z i)) := by
  rw [expand,suite,guard_eq]
  apply and_congr_right
  intro _
  rw [CNF.eval,List.all_eq_true]
  constructor
  · intro h i hi
    apply (row_eq _ _ _ _).mp
    exact List.all_eq_true.mpr fun c hc => h c
      (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hc⟩)
  · intro h c hc
    obtain ⟨i,p,q⟩ := List.mem_flatMap.mp hc
    exact List.all_eq_true.mp ((row_eq _ _ _ _).mpr (h i (List.mem_range.mp p))) _ q

theorem answer (z : W) : (expand z).encode∈ThreeSAT.language ↔ asks z := by
  rw [ThreeSAT.encode_mem_language_iff,and_iff_right (valid z)]
  constructor
  · rintro ⟨x,a⟩
    obtain ⟨l,h⟩ := (formula z x).mp a
    refine ⟨_,l,fun i hi => ⟨_,(h i hi).1,?_,(h i hi).2⟩⟩
    intro common
    rw [index,ite_eq_left common]
  · rintro ⟨b,p,can⟩
    have pick (i : ℕ) : ∃ t, i<size z → fits z i b t := by
      by_cases l : i<size z
      · obtain ⟨t,e⟩ := can i l
        exact ⟨t,fun _ => e⟩
      · exact ⟨false,fun e => (l e).elim⟩
    choose f ok using pick
    let x := b :: List.ofFn (fun i : Fin (size z) => f i.val)
    have atRow (i : ℕ) (h : i<size z) : Assignment.get x (index z i)=f i := by
      rw [index]
      split
      · rename_i fixed
        exact ((ok i h).2.1 fixed).symm
      · simp only [x,Assignment.get,List.getElem?_cons_succ]
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact h),List.getElem_ofFn];rfl
    refine ⟨x,(formula _ _).mpr ⟨p,fun i hi => ?_⟩⟩
    rw [atRow _ hi]
    exact ⟨(ok i hi).1,(ok i hi).2.2⟩

theorem two_instances :
    (expand (sample false)).Is3CNF ∧ (expand (sample true)).Is3CNF ∧
    (expand (sample false)).encode∈ThreeSAT.language ∧
    (expand (sample true)).encode∉ThreeSAT.language :=
  ⟨valid _,valid _,(answer _).mpr local_yes,mt (answer _).mp global_no⟩

end
end Elevator.Middle
#print axioms Elevator.Middle.answer
#print axioms Elevator.Middle.two_instances
