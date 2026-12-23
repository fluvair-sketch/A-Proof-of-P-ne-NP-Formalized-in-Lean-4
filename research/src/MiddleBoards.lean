import PNP.PrefixLanguage
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
The middle-only experiment. The two reverse constructions BELOW
have no field for the original CNF, its prefix, a witness, a pointer,
or any previously accessed tape. The state is the set of admissible
orientations. The port is a coordinate of the newly generated board.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

abbrev W := List Bool
abbrev Slot := Bool × Bool
def lost (b : Bool) : Slot := (!b,!b)
abbrev State := Bool × Bool
def allow (m : State) (b : Bool) := if b then m.2 else m.1
def one (b : Bool) : State := (!b,b)
def both : State := (true,true)
def choose (m : State) : Bool := !m.1
def wire (m : State) := [m.1,m.2]
def guard (ok required : Bool) : Clause :=
  [⟨required,0⟩,⟨required,0⟩,⟨if ok then !required else required,0⟩]
def left (m : State) : CNF := [guard m.1 true,guard m.2 false]
def right (m : State) (a : Slot) : CNF :=
  left m ++ [[⟨a.1,0⟩,⟨a.2,0⟩,⟨a.2,0⟩]]
def seed (m : State) : W × W := ((left m).encode,[])
def accepts (m : State) (a : Slot) := ∃ b, allow m b=true ∧ a≠lost b
def holds (m : State) (a : Slot) := ∀ b, allow m b=true → a≠lost b

theorem shapes (m : State) (a : Slot) :
    (left m).Is3CNF ∧ (right m a).Is3CNF ∧
    (left m).encode.length=28 ∧ (right m a).encode.length=42 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro c h
    simp only [left,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rfl
  · intro c h
    simp only [right,left,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl)|rfl <;> rfl
  · simp only [left,guard,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length]
  · simp only [right,left,guard,List.cons_append,List.nil_append,CNF.length_encode,
      Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length]

theorem left_eval (m : State) (w : W) :
    CNF.eval w (left m)=true ↔ allow m (Assignment.get w 0)=true := by
  rcases m with ⟨l,r⟩
  simp only [left,guard,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,List.any_nil,Lit.eval]
  generalize Assignment.get w 0 = b
  revert l r b
  decide

theorem right_eval (m : State) (a : Slot) (w : W) :
    CNF.eval w (right m a)=true ↔ allow m (Assignment.get w 0)=true ∧ a≠lost (Assignment.get w 0) := by
  have e : CNF.eval w [[⟨a.1,0⟩,⟨a.2,0⟩,⟨a.2,0⟩]]=true ↔ a≠lost (Assignment.get w 0) := by
    simp only [CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,List.any_nil,Lit.eval]
    generalize Assignment.get w 0 = b
    revert a b
    decide
  rw [right,CNF.eval,List.all_append,Bool.and_eq_true]
  exact and_congr (left_eval m w) e

theorem left_bit (m : State) (b : Bool) : PNP.PrefixLanguage.Live (left m).encode [b] ↔ allow m b=true := by
  constructor
  · rintro ⟨w,⟨⟨φ,e,_,sat⟩,_⟩,t,et⟩
    have same : left m=φ := CNF.encode_injective e
    subst φ
    rw [← et] at sat
    exact (left_eval _ _).mp sat
  · intro ok
    have r := shapes m (false,false)
    have cert : ThreeSAT.Witness (left m).encode [b] :=
      ⟨⟨left m,rfl,by rw [r.2.2.1,List.length_singleton];decide,(left_eval _ _).mpr ok⟩,
        (ThreeSAT.Syntax.encode_mem_language_iff _).mpr r.1⟩
    exact ⟨[b],cert,List.prefix_rfl⟩

theorem right_decision (m : State) (a : Slot) :
    (right m a).encode∈ThreeSAT.language ↔ accepts m a := by
  rw [ThreeSAT.encode_mem_language_iff,and_iff_right (shapes m a).2.1]
  exact ⟨fun ⟨w,sat⟩ => ⟨_,(right_eval m a w).mp sat⟩,
    fun ⟨b,p,q⟩ => ⟨[b],(right_eval _ _ _).mpr ⟨p,q⟩⟩⟩

theorem single (b : Bool) (a : Slot) :
    accepts (one b) a ↔ a≠lost b := by
  have e : ∀ t, allow (one b) t=true ↔ t=b := by cases b <;> decide
  simp [accepts,e]

theorem free (a : Slot) : accepts both a := by
  exact (by unfold accepts;decide : ∀ a, accepts both a) a
theorem all (a : Slot) : holds both a ↔ a.1≠a.2 := by
  exact (by unfold holds;decide : ∀ a : Slot, holds both a ↔ a.1≠a.2) a

theorem common_choice : ∀ m : State, (∃ b, allow m b=true) → allow m (choose m)=true := by
  simp only [Bool.exists_bool];decide

def opened (m : State) := Finset.univ.filter (accepts m)
def mandatory (m : State) := Finset.univ.filter (holds m)

theorem by_state (m : State) :
    opened m = if m.1 then (if m.2 then Finset.univ else Finset.univ.erase (lost false))
      else (if m.2 then Finset.univ.erase (lost true) else ∅) := by
  rcases m with ⟨u,v⟩
  ext a
  simp only [opened,Finset.mem_filter,Finset.mem_univ,true_and,accepts,Bool.exists_bool]
  revert u v a
  decide

theorem parity (m : State) :
    ((opened m).card%2=1 ↔ m.1≠m.2) ∧
    ((opened m).card=3 ↔ ∃! b, allow m b=true) := by
  rw [by_state]
  have e : (∃! b, allow m b=true) ↔ m.1≠m.2 := by
    unfold ExistsUnique
    simp only [Bool.exists_bool]
    revert m;decide
  rw [e];clear e;revert m;decide

theorem erased : (opened both).card=4 ∧ (mandatory both).card=2 := by
  have x : mandatory both={(false,true),(true,false)} := by
    ext a
    simp only [mandatory,Finset.mem_filter,Finset.mem_univ,true_and,all,Finset.mem_insert,Finset.mem_singleton]
    revert a;decide
  rw [x,by_state]
  decide

end
end Elevator.Middle
#print axioms Elevator.Middle.left_bit
#print axioms Elevator.Middle.right_decision
#print axioms Elevator.Middle.parity
#print axioms Elevator.Middle.erased
