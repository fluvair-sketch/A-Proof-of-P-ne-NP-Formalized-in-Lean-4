import ThirdNativeTest
import ThirdRejoin

/-! A nonconstant native test. Two descriptions have identical
transitions on every nonempty input. The difference on the empty
input matters to a counterfactual KEEP at the fixed input 01. -/
namespace CoastlineQ.Neighbor
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open NativeJoin
open scoped Classical
noncomputable section

def beginAct : DescAct := ⟨1,.one,.blank,.right,.right,.right⟩
def answerAct (b : Bool) : DescAct := ⟨2,.one,.ofBool b,.stay,.stay,.stay⟩
def desc (b : Bool) : TMDesc :=
  ⟨2,0,2,[⟨0,.start,.start,.start,beginAct⟩,
    ⟨1,.zero,.blank,.blank,answerAct false⟩,
    ⟨1,.one,.blank,.blank,answerAct true⟩,
    ⟨1,.blank,.blank,.blank,answerAct b⟩]⟩

def machine (b : Bool) := (desc b).toTM
def x : Bits := [false,true]
def start (b : Bool) := (machine b).initCfg x
def inputTask : Language := {u | u.head?.getD false=true}

theorem actual (b : Bool) (u : Bits) :
    ∃ c : Cfg 1 (machine b).Q, (machine b).reachesIn 2 ((machine b).initCfg u) c ∧
      (machine b).halted c ∧ c.output.cells 1=Γ.ofBool (u.head?.getD b) ∧
      (c.work 0).cells 1=Γ.one := by
  let D := machine b
  let k := (D.step (D.initCfg u)).getD (D.initCfg u)
  let v := (D.step k).getD k
  refine ⟨v,TM.reachesIn.step (c'':=k) ?_ (TM.reachesIn.step ?_ .zero),?_⟩
  · rfl
  · cases u with
    | nil => rfl
    | cons a u => cases a <;> rfl
  · cases u with
    | nil => cases b <;> exact ⟨rfl,rfl,rfl⟩
    | cons a u => cases a <;> exact ⟨rfl,rfl,rfl⟩

theorem timed : (machine false).DecidesInTime inputTask (fun _ => 2) := by
  intro u
  obtain ⟨c,p,h,y,_⟩ := actual false u
  refine ⟨c,2,le_rfl,p,h,?_,?_⟩
  · intro yes
    rw [y,show u.head?.getD false=true from yes];rfl
  · intro no
    rw [y,Bool.eq_false_iff.mpr (show ¬u.head?.getD false=true from no)];rfl

theorem result (b : Bool) (u : Bits) :
    Elevator.Third.Verdict (machine b) u (u.head?.getD b) := by
  obtain ⟨c,p,h,y,_⟩ := actual b u
  refine ⟨2,?_⟩
  rw [show Elevator.Third.run (machine b) u 2=c from Elevator.Third.sim _ p]
  exact ⟨h,y⟩

theorem correct (b : Bool) : Elevator.History.Correct (machine b) inputTask ↔ b=false := by
  constructor
  · intro ok
    have v : Elevator.Third.Verdict (machine b) [] false :=
      Elevator.Third.Tail.outcome ok (iff_of_false (fun z => Bool.false_ne_true z) Bool.false_ne_true)
    exact Elevator.Third.unique (result b []) v
  · rintro rfl
    exact Elevator.History.correct_of_time timed

def checkBit (D : TMDesc) (m : Meta D.toTM.Q) :=
  (!(m.state.val%2 == 1) || (m.inputHead%2 == 1))
def upstream (D : TMDesc) : BoolInv 2 D.toTM.Q := fun _ m _ _ => checkBit D m
def always (D : TMDesc) : Stage D.toTM.Q := fun _ _ => true

theorem origin {i : ℕ} (e : (start false).input.cells i=Γ.start) : i=0 := by
  by_contra h
  exact Elevator.Third.Walk.not_marker x (Nat.pos_of_ne_zero h) e

theorem odd (i : ℕ) (l : i%2=1) : (start false).input.cells i≠Γ.one := by
  change Elevator.Third.tape x i≠Γ.one
  by_cases h : i=1
  · subst i;exact (by decide : Γ.zero≠Γ.one)
  · have gt : x.length < i := by change 2 < i;omega
    rw [Elevator.Third.Rejoin.outside _ _ gt];decide

set_option maxHeartbeats 2800000 in
theorem image (q : Fin 5) (s a o : Γ) :
    let r := (machine false).δ q s (fun _ => a) o
    (r.1.val=2 ∨ (s=Γ.start ∧ r.2.2.2.1=Dir3.right)) ∧
    (o≠Γ.one → r.2.2.1.toΓ=Γ.one → q.val=1 ∧ s=Γ.one) := by
  fin_cases q <;> cases s <;> cases a <;> cases o <;> decide

theorem steady (m : Meta (machine false).Q) (a o : Γ) :
    checkBit (desc false) (nextMeta (machine false) (start false).input.cells m a o)=true := by
  obtain h|⟨s,r⟩ := (image m.state ((start false).input.cells m.inputHead) a o).1
  · simp only [checkBit,nextMeta,h];rfl
  · have hit : moveIndex m.inputHead
       ((machine false).δ m.state ((start false).input.cells m.inputHead) (fun _ => a) o).2.2.2.1 = 1 :=
      by rw [r,origin s];rfl
    simp only [checkBit,nextMeta,hit]
    exact Bool.or_true _

theorem protect (d : ℕ) :
    Source (machine false) (start false) d (upstream (desc false)) (always (desc false)) := by
  refine ⟨fun _ _ => rfl,?_,?_,fun _ _ _ _ => rfl,?_,?_⟩
  · intro t _ m a v _ _ _ _
    exact steady _ _ _
  · intro _ i
    cases i with
    | zero => exact (by decide : Γ.start≠Γ.one)
    | succ i => exact (by decide : Γ.blank≠Γ.one)
  · intro t _ m w o _ _ prev _ write
    obtain ⟨h,seen⟩ := (late_iff _ _ _ _ _ _).mp prev
    have old : o≠Γ.one := (pair_iff _ _).mp (seen rfl) 1 m.outHead rfl
    obtain ⟨q,s⟩ := (image m.state ((start false).input.cells m.inputHead) w o).2 old write
    change checkBit (desc false) m=true at h
    have forced : m.inputHead%2=1 := by simpa [checkBit,q] using h
    exact odd _ forced s
  · intro t _ m a v _ _ _ _ off
    exact False.elim (Bool.false_ne_true off.symm)

end
end CoastlineQ.Neighbor
#print axioms CoastlineQ.Neighbor.actual
#print axioms CoastlineQ.Neighbor.correct
#print axioms CoastlineQ.Neighbor.protect
