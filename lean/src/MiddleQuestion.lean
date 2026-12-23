import MiddleBoards
import Complexitylib.Classes.P.BoundedQuant

/-!
An actual unbounded P-instance, not a single answer bit. Its encoded
data are the two permitted directions, the quantifier (common/per-row),
and the two columns of an arbitrary finite list of requested addresses.
All later computations take this instance alone.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

def read (z : W) (i : ℕ) := z[i]?.getD false
def decode (z : W) : State := (read z 0,read z 1)
def state (z : W) := decode (pairFst z)
def mode (z : W) := read (pairFst (pairSnd z)) 0
def col (s : Bool) (z : W) :=
  if s then pairSnd (pairSnd (pairSnd z)) else pairFst (pairSnd (pairSnd z))
def size (z : W) := (col false z).length
def taskAt (z : W) (i : ℕ) : Slot := (read (col false z) i,read (col true z) i)
def jobs (share : Bool) (l r : W) := pair [share] (pair l r)
def board (m : State) (tasks : W) := pair (wire m) tasks

def fits (z : W) (i : ℕ) (b t : Bool) :=
  allow (state z) t=true ∧ (mode z=true → t=b) ∧ taskAt z i≠lost t
def asks (z : W) :=
  ∃ b : Bool, allow (state z) b=true ∧ ∀ i<size z, ∃ t : Bool, fits z i b t
def language : Language := {z | asks z}

theorem decode_wire (m : State) : decode (wire m)=m := rfl
theorem board_state (m : State) (t : W) : state (board m t)=m := by
  rw [state,board,pairFst_pair,decode_wire]
theorem parse (m : State) (b : Bool) (l r : W) :
    let z := board m (jobs b l r)
    state z=m ∧ mode z=b ∧ size z=l.length ∧ ∀ i, taskAt z i=(read l i,read r i) := by
  simp [state,decode_wire,mode,size,taskAt,col,board,jobs,read]

theorem global_iff {z : W} (h : mode z=true) :
    asks z ↔ ∃ b, allow (state z) b=true ∧ ∀ i<size z, taskAt z i≠lost b := by
  constructor
  · rintro ⟨b,ok,p⟩
    refine ⟨b,ok,fun i hi => ?_⟩
    obtain ⟨t,_,same,hit⟩ := p i hi
    exact same h ▸ hit
  · rintro ⟨b,ok,p⟩
    exact ⟨b,ok,fun i hi => ⟨b,ok,fun _ => rfl,p i hi⟩⟩

theorem local_iff {z : W} (h : mode z=false) :
    asks z ↔ (∃ b, allow (state z) b=true) ∧ ∀ i<size z, accepts (state z) (taskAt z i) := by
  constructor
  · rintro ⟨b,ok,p⟩
    refine ⟨⟨b,ok⟩,fun i hi => ?_⟩
    obtain ⟨t,q,_,hit⟩ := p i hi
    exact ⟨t,q,hit⟩
  · rintro ⟨⟨b,ok⟩,p⟩
    refine ⟨b,ok,fun i hi => ?_⟩
    obtain ⟨t,q,hit⟩ := p i hi
    exact ⟨t,q,fun e => (Bool.false_ne_true (h.symm.trans e)).elim,hit⟩

theorem col_fp (s : Bool) : col s∈FP := by
  have p := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  cases s
  · exact mem_FP_comp p pairFst_mem_FP
  · exact mem_FP_comp p pairSnd_mem_FP
theorem size_fp : UnaryFn size := UnaryFn.length (col_fp false)
theorem mode_fp : FPPred (fun z => mode z=true) :=
  FPPred.getBit (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP) (UnaryFn.const 0)
theorem flag_fp (b : Bool) : FPPred (fun z => allow (state z) b=true) := by
  cases b
  · exact FPPred.getBit pairFst_mem_FP (UnaryFn.const 0)
  · exact FPPred.getBit pairFst_mem_FP (UnaryFn.const 1)
theorem at_fp (j : Bool) : FPPred (fun z => read (col j (pairFst z)) (pairSnd z).length=true) :=
  FPPred.getBit (mem_FP_comp pairFst_mem_FP (col_fp j)) UnaryFn.index

theorem fits_fp (b t : Bool) :
    FPPred (fun z => fits (pairFst z) (pairSnd z).length b t) := by
  have choice (j : Bool) : FPPred (fun z => read (col j (pairFst z)) (pairSnd z).length=t) := by
    cases t
    · exact (at_fp j).not.of_iff (fun _ => by simp)
    · exact at_fp j
  have required := (mode_fp.comp pairFst_mem_FP).not.or (FPPred.const (t=b))
  have gate := (choice false).or (choice true)
  apply ((flag_fp t).comp pairFst_mem_FP |>.and (required.and gate)).of_iff
  intro z
  have test : ∀ a : Slot, (a.1=t ∨ a.2=t) ↔ a≠lost t := by cases t <;> decide
  unfold fits
  exact and_congr_right fun _ => and_congr (by tauto)
    (test (taskAt (pairFst z) (pairSnd z).length))

theorem exists_bool_fp {R : W → Bool → Prop} (test : ∀ i, FPPred (fun z => R z i)) :
    FPPred (fun z => ∃ i, R z i) := ((test false).or (test true)).of_iff fun _ => Bool.exists_bool.symm

theorem test_fp : FPPred asks := by
  apply exists_bool_fp
  intro b
  have each := exists_bool_fp
    (R:=fun z t => fits (pairFst z) (pairSnd z).length b t) (fits_fp b)
  apply ((flag_fp b).and (FPPred.forall_lt size_fp each)).of_iff
  intro z
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]

theorem in_P : language∈P := FPPred.mem_P test_fp

def sample (share : Bool) := board both
  (jobs share [false,false,true,true] [false,true,false,true])

theorem local_yes : asks (sample false) := by
  apply (local_iff (by rfl)).mpr
  rw [sample,board_state]
  exact ⟨⟨false,rfl⟩,fun _ _ => free _⟩

theorem global_no : ¬asks (sample true) := by
  intro a
  obtain ⟨b,_,p⟩ := (global_iff (z:=sample true) (by rfl)).mp a
  cases b
  · exact p 3 (by decide) rfl
  · exact p 0 (by decide) rfl

theorem changing_only_the_question :
    state (sample true)=state (sample false) ∧
    size (sample true)=4 ∧ size (sample false)=4 ∧
    (∀ i, taskAt (sample true) i=taskAt (sample false) i) ∧
    asks (sample false) ∧ ¬asks (sample true) :=
  ⟨rfl,rfl,rfl,fun _ => rfl,local_yes,global_no⟩

end
end Elevator.Middle
#print axioms Elevator.Middle.in_P
#print axioms Elevator.Middle.changing_only_the_question
