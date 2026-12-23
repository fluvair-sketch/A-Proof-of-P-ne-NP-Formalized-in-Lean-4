import K15Board
import MiddleJoin

namespace Elevator.Middle
open scoped Classical
noncomputable section

def matchPlate (l r : W) (x : K15Board.W) :=
  K15Board.cut (phase l) (phase r) (phase r) x

theorem plate_unique (l r : W) : (∃! x, matchPlate l r x) ↔ agrees l r := by
  change (∃! x, K15Board.cut (phase l) (phase r) (phase r) x) ↔ phase l=phase r
  rw [K15Board.copier];simp

theorem plate_exists (l r : W) : (∃ x, matchPlate l r x) ↔ agrees l r := by
  constructor
  · rintro ⟨x,p⟩;exact (K15Board.through p).1
  · exact fun h => ((plate_unique l r).mpr h).exists

theorem second_fault {l : W} (ok : acceptsLeft both l) :
    ∃! a, (∃ r, acceptsRight both a r) ∧
      (∀ r, acceptsRight both a r → phase r=(!phase l) ∧ ¬∃ x, matchPlate l r x) := by
  simp_rw [plate_exists]
  have real (a : Slot) : (∃ r, acceptsRight both a r) ↔
      (right both a).encode∈Complexity.SAT.ThreeSAT.language :=
    (Complexity.SAT.ThreeSAT.mem_language_iff_witness _).symm
  simp_rw [real]
  exact exceptional ok

end
end Elevator.Middle
#print axioms Elevator.Middle.plate_unique
#print axioms Elevator.Middle.second_fault
