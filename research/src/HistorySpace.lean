import HistoryCode

/-! Bound a crossing by the contents of its *individual* physical
configuration. A second lemma reduces this to the maximum writable
head position of just this run. No reach bound for the input head
is needed in that second, stronger space convention. -/
namespace Elevator.History
open Complexity KnotRoundTrip.Next Multiple
open scoped Classical
noncomputable section
variable {n S s : ℕ} {M : TM n} {x : List Bool}

def Beyond (s : ℕ) (t : Complexity.Tape) : Prop :=
  ∀ j : ℕ, s+2≤j → t.cells j=Γ.blank
def FitsTape (s : ℕ) (t : Complexity.Tape) := t.head≤s+1 ∧ Beyond s t
def Resident {Q : Type} (c : Cfg n Q) (s : ℕ) := (∀ i, FitsTape s (c.work i)) ∧ FitsTape s c.output

theorem restores {t : Complexity.Tape} (h : FitsTape s t) :
    restore (pack s t)=t := by
  have head := position h.1
  have cells : (restore (pack s t)).cells=t.cells := by
    funext j
    by_cases p : j<s+2
    · exact known t p
    · simp only [restore,dite_eq_right p];exact (h.2 _ (Nat.le_of_not_lt p)).symm
  exact congrArg₂ Complexity.Tape.mk head cells

theorem cheap {c : Cfg n M.Q} (h : Resident c s) (S : ℕ) :
    (word M S (Multiple.index M S c)).length≤price M s := by
  rw [length]
  apply lean_price
  apply Nat.find_min' (exists_width M S _)
  refine ⟨capture M s c,?_⟩
  simp only [expand,capture,Multiple.index,restores h.2,restores (h.1 _)]
  rfl

def Uses (M : TM n) (x : List Bool) (s : ℕ) : Prop :=
  ∀ c, M.reaches (M.initCfg x) c →
    (∀ i, (c.work i).head≤s) ∧ c.output.head≤s+1

theorem start (s : ℕ) : Beyond s (Complexity.Tape.init []) := by
  intro j bound
  simp [Complexity.Tape.init,show j≠0 by omega]

theorem unchanged {t : Complexity.Tape} (h : Beyond s t) (le : t.head≤s+1)
    (a : Γ) (d : Dir3) : Beyond s (t.writeAndMove a d) := by
  intro j big
  rw [Complexity.Tape.writeAndMove,Complexity.Tape.move_cells,Complexity.Tape.write]
  split
  · exact h _ big
  · simp only [Function.update_of_ne (show j≠t.head by omega),h _ big]

theorem available (use : Uses M x s) {c : Cfg n M.Q} (r : M.reaches (M.initCfg x) c) :
    Resident c s := by
  induction r with
  | refl => exact ⟨fun _ => ⟨Nat.zero_le _,start s⟩,Nat.zero_le _,start s⟩
  | @tail p q prev step ih =>
    have here := use q (Relation.ReflTransGen.tail prev step)
    have ne := TM.state_ne_qhalt_of_step (tm:=M) (c:=p) (c':=q) step
    change M.step p=some q at step
    rw [TM.step,ite_eq_right ne] at step
    have eq := (Option.some.inj step).symm
    refine ⟨fun i => ⟨Nat.le_succ_of_le (here.1 i),?_⟩,here.2,?_⟩
    · rw [eq];exact unchanged (ih.1 i).2 (ih.1 i).1 _ _
    · rw [eq];exact unchanged ih.2.2 ih.2.1 _ _

end
end Elevator.History
#print axioms Elevator.History.cheap
#print axioms Elevator.History.available
