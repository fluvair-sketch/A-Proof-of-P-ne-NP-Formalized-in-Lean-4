import MiddleFinal
import MiddlePlate

/-! Two distinct notions of loss on the same, fully available P board.
Before imposing agreement with one left word, all four right
ports can be alive. After imposing the genuine K15 equal-bit cut
only three can be alive. The exceptional port itself is satisfiable.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

def compatible (m : State) (l : W) :=
  Finset.univ.filter fun a => ∃ r, acceptsRight m a r ∧ ∃ x, matchPlate l r x

theorem align {m : State} {l : W} (p : acceptsLeft m l) :
    compatible m l = Finset.univ.erase (lost (phase l)) := by
  ext a
  simp only [compatible,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true,
    plate_exists]
  exact fixed_left p a

theorem count {m : State} {l : W} (p : acceptsLeft m l) :
    (compatible m l).card=3 := by
  rw [align p,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [Slot]

theorem independent_vs_joined {l : W} (p : acceptsLeft both l) :
    (opened both).card=4 ∧ (compatible both l).card=3 ∧
    opened both \ compatible both l={lost (phase l)} ∧
    (right both (lost (phase l))).encode∈ThreeSAT.language ∧
    (∀ r, acceptsRight both (lost (phase l)) r →
      phase r=(!phase l) ∧ ¬∃ x, matchPlate l r x) := by
  refine ⟨erased.1,count p,?_,(right_decision _ _).mpr (free _),?_⟩
  · rw [align p]
    ext a
    simp only [Finset.mem_sdiff,opened,Finset.mem_filter,Finset.mem_univ,free,
      Finset.mem_erase,and_true,true_and,not_ne_iff,Finset.mem_singleton]
  · intro r yes
    have ne : ¬agrees l r :=
      fun h => (fixed_left p _).mp ⟨r,yes,h⟩ rfl
    rw [plate_exists]
    exact ⟨(by decide : ∀ b c : Bool, b≠c → c=(!b)) _ _ ne,ne⟩

theorem xor_exclusion (m : State) (l r : W) (odd : (opened m).card%2=1) :
    asks (question m false l r) ↔ asks (question m true l r) := by
  refine ⟨fun yes => ?_,relax⟩
  by_contra no
  have mEq := ((obstruction m l r).mp ⟨yes,no⟩).1
  exact ((parity m).1.mp odd) (by rw [mEq];rfl)

theorem joint_exact (m : State) (l r : W) :
    rightBoard (question m true l r)∈ThreeSAT.language ↔
      ∃ w, acceptsLeft m w ∧ ∀ i<l.length,
        ∃ v, acceptsRight m (request l r i) v ∧ ∃! x, matchPlate w v x := by
  rw [rightBoard,answer,coupled]
  simp only [lifts,plate_unique]

theorem phase_known (q : W) (b : Bool) (p : ∀ t, branch q t ↔ t=b) (a : Slot) :
    ((right (possibilities q) a).encode∈ThreeSAT.language ↔ a≠lost b) ∧
    (opened (possibilities q)).card=3 := by
  rw [forced p,right_decision,single]
  exact ⟨Iff.rfl,((parity (one b)).2).mpr (by
    refine ⟨b,by cases b <;> rfl,fun d h => ?_⟩
    cases b <;> cases d <;> first | rfl | contradiction)⟩

theorem no_same_question_contradiction (z : W) :
    (z∈source ↔ compress z∈language) ∧
    (compress z∈language ↔ rightBoard (compress z)∈ThreeSAT.language) ∧
    (z∈source ↔ rightBoard (compress z)∈ThreeSAT.language) :=
  ⟨(same_question z).2.1,(same_question z).2.2,end_to_end z⟩

end
end Elevator.Middle
#print axioms Elevator.Middle.independent_vs_joined
#print axioms Elevator.Middle.xor_exclusion
#print axioms Elevator.Middle.joint_exact
#print axioms Elevator.Middle.phase_known
#print axioms Elevator.Middle.no_same_question_contradiction
